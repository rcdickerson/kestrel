//! The main entry point for KestRel executions.

use clap::{Parser, ValueEnum};
use kestrel::crel::unaligned::*;
use kestrel::elaenia::parser::parse_elaenia_spec;
use kestrel::elaenia::tasks::elaenia_context::ElaeniaContext;
use kestrel::elaenia::tasks::elaenia_invars::*;
use kestrel::elaenia::tasks::insert_specs::*;
use kestrel::elaenia::tasks::mark_choice_functions::MarkChoiceFunctions;
use kestrel::elaenia::tasks::set_parameters::SetParameters;
use kestrel::elaenia::tasks::solve_sketch::*;
use kestrel::elaenia::tasks::syntactic_alignment::*;
use kestrel::elaenia::tasks::write_dafny::*;
use kestrel::elaenia::tasks::write_sketch::*;
use kestrel::kestrel_context::KestrelContext;
use kestrel::output_mode::*;
use kestrel::spec::parser::parse_kestrel_spec;
use kestrel::workflow::*;
use kestrel::workflow::task::*;
use kestrel::workflow::context::*;

const WORKING_DIR: &str = "./.kestrel-work";

#[derive(Parser)]
#[command(author, version, about, long_about = None)]
struct Args {
  /// Main Input file. Not needed when --left and --right are given.
  #[arg(short, long)]
  input: Option<String>,

  /// Left Input file.
  #[arg(short, long)]
  left: Option<String>,

  /// Right Input file
  #[arg(long)]
  right: Option<String>,

  /// Spec for Rust + C Input files
  #[arg(long)]
  spec: Option<String>,

  /// include if right file is rust code
  #[arg(long)]
  is_rust: bool,

  /// Specification format.
  #[arg(long, value_enum, default_value_t = SpecFormat::Kestrel)]
  spec_format: SpecFormat,

  /// Output file.
  #[arg(short, long)]
  output: Option<String>,

  /// Output format.
  #[arg(long, value_enum, default_value_t = OutputMode::Dafny)]
  output_mode: OutputMode,

  /// Append verification summary data as a comma-separated value line
  /// in the given file. Useful for collecting results over batches of
  /// verification tasks.
  #[arg(long)]
  output_summary: Option<String>,

  /// Write per-task timings to the given file.
  #[arg(long)]
  output_timings: Option<String>,

  /// Output a dot file representation of the e-graph.
  #[arg(short, long)]
  dot: bool,

  /// Which technique to use for extracting the aligned program from the
  /// saturated e-graph.
  #[arg(value_enum, default_value_t = ExtractorArg::SA)]
  extractor: ExtractorArg,

  /// If set, infers invariants via Houdini-style refinement.
  #[arg(long)]
  infer_invariants: bool,

  /// If set, the translation workflow hands spec repair a dtrace of the
  /// unaligned product.
  #[arg(long)]
  dtrace: bool,

  /// Verifier timeout in seconds for the translation workflow.
  #[arg(long)]
  timeout: Option<u64>,

  /// How many iterations to use when running simulated annealing.
  #[arg(long, default_value_t=3000)]
  sa_max_iterations: usize,

  /// Start simulated annealing from a random element instead of
  /// count loops alignment.
  #[arg(long)]
  sa_start_random: bool,

  /// Count and print the size of the alignment state space.
  #[arg(short, long)]
  space_size: bool,

  /// Provide verbose output.
  #[arg(short, long)]
  verbose: bool,


  // Ablation study flags for cost function.

  /// Disable loop fusion counting in the cost function.
  #[arg(long)]
  af_fusion: bool,

  /// Disable runoff loop iteration counting in the cost function.
  #[arg(long)]
  af_runoffs: bool,
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
enum SpecFormat {
  /// Default Kestrel specification format; everything is universally
  /// quantified.
  Kestrel,

  /// Elaenia forall-exists specification format.
  Elaenia,

  /// Two input files (--left, --right) with a separate spec file (--spec).
  Translation,
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
enum ExtractorArg {
  /// Local cost function extractor that minimizes total number of loops.
  CountLoops,

  /// Non-local extraction which optimizes an objective function via simulated
  /// annealing.
  SA,

  /// Output the naive product program without doing any alignment.
  Unaligned,
}

impl ExtractorArg {
  fn tag(&self) -> String {
    match self {
      ExtractorArg::CountLoops => "count-loops".to_string(),
      ExtractorArg::SA         => "sa".to_string(),
      ExtractorArg::Unaligned  => "unaligned".to_string(),
    }
  }
}

fn main() {
  setup_working_dir().expect("Unable to create working directory.");
  let args = Args::parse();
  match args.spec_format {
    SpecFormat::Kestrel => kestrel_workflow(args),
    SpecFormat::Elaenia => elaenia_workflow(args),
    SpecFormat::Translation => translation_workflow(args),
  };
}

fn setup_working_dir() -> Result<(), std::io::Error> {
  let dir = std::fs::canonicalize(WORKING_DIR.to_string())?;
  std::fs::remove_dir_all(&dir)?;
  std::fs::create_dir_all(&dir)?;
  Ok(())
}

fn add_verification(workflow: &mut Workflow<KestrelContext>, output_mode: OutputMode) {
  match output_mode {
    OutputMode::Daikon  => panic!("No verifier is setup for output mode Daikon."),
    OutputMode::Dafny   => {
      workflow.add_task_unless_verifed(InvarsDaikon::new(None));
      workflow.add_task_unless_verifed(Houdafny::new(None));
    },
    OutputMode::FramaC  => {
      workflow.add_task_unless_verifed(InvarsDaikon::new(None));
      workflow.add_task_unless_verifed(FramaC::new(None));
    },
    OutputMode::Icra    => panic!("No verifier is setup for output mode Icra."),
    OutputMode::Seahorn => {
      workflow.add_task_unless_verifed(InvarsDaikon::new(None));
      workflow.add_task_unless_verifed(Seahorn::new(None));
    }
    OutputMode::SvComp  => panic!("No verifier is setup for output mode SvComp."),
  };
}

fn add_translation_verification(workflow: &mut Workflow<KestrelContext>, output_mode: OutputMode, timeout: Option<u64>) {
  match output_mode {
    OutputMode::Daikon  => panic!("No translator verifier is setup for output mode Daikon."),
    OutputMode::Dafny   => panic!("No translator verifier is setup for output mode Dafny."),
    OutputMode::FramaC  => workflow.add_task_unless_verifed(FramaC::new(timeout.or(Some(60)))),
    OutputMode::Icra    => panic!("No translator verifier is setup for output mode Icra."),
    OutputMode::Seahorn => workflow.add_task_unless_verifed(Seahorn::new(timeout.or(Some(60)))),
    OutputMode::SvComp  => panic!("No translator verifier is setup for output mode SvComp."),
  };
}

/// The high-level KestRel workflow is:
///   1. Read in a C file and parse its @KESTREL spec.
///   2. Convert the C into CRel. CRel is a C-like IR which can represent
///      relational control flow structures.
///   3. Convert the CRel into Eggroll, an s-expression based representation
///      of CRel defined in the way the Egg library expects languages.
///   4. Hand the Eggroll off to Egg and ask Egg to perform equality saturation.
///   5. Extract an aligned program using the technique requested by the user.
///   6. Convert the extracted Eggroll back to CRel, and then into a
///      final product program.
///
/// The reason we have two IRs (CRel and Eggroll) is to separate two
/// orthogonal translation concerns: 1) converting between
/// non-relational and relational programs, and 2) packaging programs
/// into an Egg-compatible language definition.
fn kestrel_workflow(args: Args) {
  let input = args.input.as_ref().expect("No input file provided.");
  let path = std::path::Path::new(input);
  let out_dir = path.parent().unwrap_or(std::path::Path::new(".")).join("output");
  std::fs::create_dir_all(&out_dir).expect("Failed to create output directory");
  let mut raw_crel = kestrel::crel::parser::parse_c_file(input);
  let spec = parse_kestrel_spec(input).unwrap();

  if args.extractor == ExtractorArg::Unaligned {
    // Annotated invariants are relational.
    raw_crel.clear_invariants();
  }

  let unaligned_crel = UnalignedCRel::from_kestrel_spec(&raw_crel, &spec);
  let unaligned_eggroll = unaligned_crel.unaligned_main.to_eggroll();
  let unaligned_path = out_dir.join("unaligned_product.c");
  println!("Writing {}...", unaligned_path.display());
  std::fs::write(&unaligned_path, unaligned_crel.unaligned_main.to_c(false, false))
    .unwrap_or_else(|err| panic!("Error writing {}: {}", unaligned_path.display(), err));

  let mut context = KestrelContext::new(input.clone(), spec);

  context.set_working_dir(WORKING_DIR.to_string());
  context.accept_unaligned_crel(unaligned_crel);
  context.accept_unaligned_eggroll(unaligned_eggroll);
  args.output.as_ref().map(|output_path| {
    context.accept_output_path(output_path.clone());
  });

  let mut workflow = Workflow::new(context);
  if args.verbose {
    workflow.add_task(PrintInfo::with_header("Unaligned Product Program",
        &|ctx: &KestrelContext| {
          ctx.unaligned_crel().as_ref()
            .expect("Missing unaligned CRel")
            .unaligned_main.to_c(false, false).to_string()
        }));
  }
  if args.dot { workflow.add_task(WriteDot::new()) }
  if args.space_size { workflow.add_task(ComputeSpace::new()) }

  match args.extractor {
    ExtractorArg::Unaligned => workflow.add_task(AlignNone::new()),
    ExtractorArg::CountLoops => workflow.add_task(AlignCountLoops::new()),
    ExtractorArg::SA => {
      if !args.sa_start_random {
        workflow.add_task(AlignCountLoops::new());
        workflow.add_task(AlignedCRel::new());
        if args.infer_invariants {
          workflow.add_task(AlignedOutput::new(args.output_mode));
          add_verification(&mut workflow, args.output_mode);
        }
      }
      let mut align_sa_task = AlignSa::new(args.sa_start_random, args.sa_max_iterations);
      if args.af_fusion  { align_sa_task.ablate_fusion() }
      if args.af_runoffs { align_sa_task.ablate_runoffs() }
      workflow.add_task_unless_verifed(align_sa_task);
    },
  }
  workflow.add_task_unless_verifed(AlignedCRel::new());
  workflow.add_task(AlignedOutput::new(args.output_mode));
  workflow.add_task(WriteProduct::new(args.output_mode, out_dir.join("aligned_product.c")));
  if args.infer_invariants { add_verification(&mut workflow, args.output_mode); }
  match args.output {
    Some(path) => workflow.add_task(WriteProduct::new(args.output_mode, std::path::PathBuf::from(path))),
    None => workflow.add_task(PrintInfo::with_header("Aligned Product Program",
        &|ctx: &KestrelContext| {
          ctx.aligned_output().as_ref().expect("Missing aligned output").clone()
        })),
  }
  workflow.add_task(PrintInfo::with_header("Per-Task Times (ms)",
      &|ctx: &KestrelContext| {
        let mut lines = Vec::new();
        for (task_name, duration) in &ctx.task_timings() {
          lines.push(format!("{}: {}", task_name, duration.as_millis()));
        }
        lines.join("\n") + "\n"
      }));
  args.output_summary.map(|location| {
    workflow.add_task(WriteSummary::new(location, vec!(args.extractor.tag())));
  });

  workflow.execute();

  println!("KestRel completed in {}ms", workflow.context().total_elapsed_time().as_millis());
  println!("Verified: {}", workflow.context().is_verified());
}

/// Verifies two programs from separate files (--left, --right) against a
/// separate spec file (--spec).
fn translation_workflow(args: Args) {
  // Required inputs: two program files and a spec file.
  let left = args.left.as_ref().expect("Translation needs a left file (--left).");
  let right = args.right.as_ref().expect("Translation needs a right file (--right).");
  let spec_path = args.spec.as_ref().expect("Translation needs a spec file (--spec).");

  let out_dir = std::path::Path::new(left).parent().unwrap_or(std::path::Path::new(".")).join("output");
  std::fs::create_dir_all(&out_dir).expect("Failed to create output directory");

  let left_crel = kestrel::crel::parser::parse_c_file(left);
  let right_crel = if args.is_rust {
    let llvm = kestrel::llvm::rust_to_llvm::compile_rust_to_llvm(right, &out_dir);
    let rellic_c = kestrel::llvm::llvm_to_c::process_llvm_file(&llvm);
    kestrel::crel::parser::parse_c_file(&rellic_c)
  } else {
    kestrel::crel::parser::parse_c_file(right)
  };
  let mut raw_crel = kestrel::crel::ast::CRel::Seq(vec![left_crel, right_crel]);
  raw_crel.remove_breaks();

  let spec = parse_kestrel_spec(spec_path).unwrap();

  if args.extractor == ExtractorArg::Unaligned {
    // Annotated invariants are relational.
    raw_crel.clear_invariants();
  }

  let unaligned_crel = UnalignedCRel::from_kestrel_spec(&raw_crel, &spec);
  let unaligned_eggroll = unaligned_crel.unaligned_main.to_eggroll();

  let dtrace_path = if args.dtrace {
    kestrel::daikon::dtrace::generate_dtrace(&unaligned_crel, WORKING_DIR, 3600)
  } else {
    None
  };

  //Hand unaligned crel, spec, and trace path to spec var mapping
  let spec = kestrel::spec::var_mapping::abduce_var_mapping(&spec, &unaligned_crel, dtrace_path.as_deref());

  let unaligned_path = out_dir.join("unaligned_product.c");
  println!("Writing {}...", unaligned_path.display());
  std::fs::write(&unaligned_path, unaligned_crel.unaligned_main.to_c(false, false))
    .unwrap_or_else(|err| panic!("Error writing {}: {}", unaligned_path.display(), err));

  let mut context = KestrelContext::new(left.clone(), spec);

  context.set_working_dir(WORKING_DIR.to_string());
  context.accept_unaligned_crel(unaligned_crel);
  context.accept_unaligned_eggroll(unaligned_eggroll);
  args.output.as_ref().map(|output_path| {
    context.accept_output_path(output_path.clone());
  });

  let mut workflow = Workflow::new(context);
  if args.verbose {
    workflow.add_task(PrintInfo::with_header("Unaligned Product Program",
        &|ctx: &KestrelContext| {
          ctx.unaligned_crel().as_ref()
            .expect("Missing unaligned CRel")
            .unaligned_main.to_c(false, false).to_string()
        }));
  }
  if args.dot { workflow.add_task(WriteDot::new()) }
  if args.space_size { workflow.add_task(ComputeSpace::new()) }

  match args.extractor {
    ExtractorArg::Unaligned => workflow.add_task(AlignNone::new()),
    ExtractorArg::CountLoops => workflow.add_task(AlignCountLoops::new()),
    ExtractorArg::SA => {
      if !args.sa_start_random {
        workflow.add_task(AlignCountLoops::new());
        workflow.add_task(AlignedCRel::new());
        workflow.add_task(AlignedOutput::new(args.output_mode));
        add_translation_verification(&mut workflow, args.output_mode, args.timeout);
      }
      let mut align_sa_task = AlignSa::new(args.sa_start_random, args.sa_max_iterations);
      if args.af_fusion  { align_sa_task.ablate_fusion() }
      if args.af_runoffs { align_sa_task.ablate_runoffs() }
      workflow.add_task_unless_verifed(align_sa_task);
    },
  }
  workflow.add_task_unless_verifed(AlignedCRel::new());
  workflow.add_task(AlignedOutput::new(args.output_mode));
  workflow.add_task(WriteProduct::new(args.output_mode, out_dir.join("aligned_product.c")));
  add_translation_verification(&mut workflow, args.output_mode, args.timeout);
  match args.output {
    Some(path) => workflow.add_task(WriteProduct::new(args.output_mode, std::path::PathBuf::from(path))),
    None => workflow.add_task(PrintInfo::with_header("Aligned Product Program",
        &|ctx: &KestrelContext| {
          ctx.aligned_output().as_ref().expect("Missing aligned output").clone()
        })),
  }
  workflow.add_task(PrintInfo::with_header("Per-Task Times (ms)",
      &|ctx: &KestrelContext| {
        let mut lines = Vec::new();
        for (task_name, duration) in &ctx.task_timings() {
          lines.push(format!("{}: {}", task_name, duration.as_millis()));
        }
        lines.join("\n") + "\n"
      }));
  args.output_summary.map(|location| {
    workflow.add_task(WriteSummary::new(location, vec!(args.extractor.tag())));
  });

  workflow.execute();

  println!("KestRel completed in {}ms", workflow.context().total_elapsed_time().as_millis());
  println!("Verified: {}", workflow.context().is_verified());
}

fn elaenia_workflow(args: Args) {
  let input = if let Some(input) = args.input {
    input
  } else {
    panic!("No input file provided.")
  };

  let mut raw_crel = kestrel::crel::parser::parse_c_file(&input);
  if args.extractor == ExtractorArg::Unaligned {
    // Annotated invariants are relational.
    raw_crel.clear_invariants();
  }

  let spec = parse_elaenia_spec(&input).unwrap();
  let unaligned_crel = UnalignedCRel::from_elaenia_spec(&raw_crel, &spec);
  let unaligned_eggroll = unaligned_crel.unaligned_main.to_eggroll();

  let mut context = ElaeniaContext::new(input.clone(), spec);
  context.set_working_dir(WORKING_DIR.to_string());
  context.set_verbose(args.verbose);
  context.accept_unaligned_crel(unaligned_crel);
  context.accept_unaligned_eggroll(unaligned_eggroll);

  let mut workflow = Workflow::new(context);
  workflow.add_task(MarkChoiceFunctions::new());
  if args.verbose {
    workflow.add_task(PrintInfo::with_header("Unaligned Product Program",
        &|ctx: &ElaeniaContext| {
          ctx.unaligned_crel().as_ref()
            .expect("Missing unaligned CRel")
            .unaligned_main.to_c(true, true).to_string()
        }));
    workflow.add_task(PrintInfo::with_header("Unaligned Eggroll",
        &|ctx: &ElaeniaContext| {
          ctx.unaligned_eggroll().as_ref()
            .expect("Missing unaligned Eggroll")
            .to_string()
        }));
  }
  if args.dot { workflow.add_task(WriteDot::new()) }
  if args.space_size { workflow.add_task(ComputeSpace::new()) }

  // Range over three settings: alignment cost function, max
  // synthesizer generator AST depth, and whether to ask sketch to
  // unroll loops.
  let mut range = Vec::new();
  for depth in 1..20 {
    for add_unrolls in [false, true] {
      for cost_function in [ElaeniaCostFunction::OptimizeStructure,
                            ElaeniaCostFunction::OptimizeChoice] {
        range.push((add_unrolls, depth, cost_function));
      }
    }
  }
  workflow.add_task(RepeatRanged::new(range, &|(add_unrolls, depth, cost_function)| {
    Box::new(CompoundTask::from(vec!(
      Box::new(SetParameters::new(add_unrolls, depth, cost_function)),
      Box::new(PrintInfo::with_header("Beginning Iteration", &|ctx: &ElaeniaContext| {
        format!("add_unrolls: {}\ndepth: {}\ncost function: {}",
                ctx.add_unrolls(),
                ctx.ast_depth(),
                ctx.cost_function().name())
      })),
      Box::new(ElaeniaSyntacticAlignmentTask::new()),
      Box::new(AlignedCRel::new()),
      Box::new(PredicateTask::new(&|ctx: &ElaeniaContext| ctx.is_verbose(),
          Box::new(PrintInfo::with_header("Candidate Aligned Eggroll", &|ctx: &ElaeniaContext| {
              ctx.aligned_eggroll().as_ref()
              .expect("Missing unaligned CRel")
              .to_string()
          })))),
      Box::new(PredicateTask::new(&|ctx: &ElaeniaContext| ctx.is_verbose(),
          Box::new(PrintInfo::with_header("Candidate Aligned Product Program", &|ctx: &ElaeniaContext| {
              ctx.aligned_crel().as_ref()
              .expect("Missing aligned CRel")
              .to_c(true, true).to_string()
          })))),
      Box::new(PredicateTask::new(&|ctx: &ElaeniaContext| {
          ctx.add_unrolls() && ctx.aligned_crel().clone().expect("Missing aligned CRel").count_loops() == 0
        }, Box::new(PrintInfo::new(&|_: &ElaeniaContext| {
          "Skipping loop unroll for program without loops.".to_string()
        })))),
      Box::new(PredicateTask::new(&|ctx: &ElaeniaContext| {
          !ctx.add_unrolls() || ctx.aligned_crel().clone().expect("Missing aligned CRel").count_loops() > 0
        }, Box::new(CompoundTask::from(vec!(
            Box::new(InsertSpecs::new()),
            Box::new(WriteSketch::new(add_unrolls)),
            Box::new(SolveSketch::new(None)),
            Box::new(if_sketch_success(ElaeniaInvars::new())),
            Box::new(if_sketch_success(Houdafny::new(None))),
        )))))),
    ))
  }, &|ctx: &ElaeniaContext| { ctx.is_verified() }));

  // If verification was successful, write the final product.
  workflow.add_task(if_verified(WriteDafny::new()));
  workflow.add_task(if_verified(PrintInfo::with_header("Aligned Product Program",
        &|ctx: &ElaeniaContext| {
          ctx.aligned_output().as_ref().expect("Missing aligned output").clone()
        })));

  workflow.add_task(PrintInfo::with_header("Per-Task Times (ms)",
      &|ctx: &ElaeniaContext| {
        let mut lines = Vec::new();
        for (task_name, duration) in &ctx.task_timings() {
          lines.push(format!("{}: {}", task_name, duration.as_millis()));
        }
        lines.join("\n") + "\n"
      }));
  workflow.add_task(PrintInfo::with_header("Extraction Settings",
      &|ctx: &ElaeniaContext| {
        let mut lines = Vec::new();
        lines.push(format!("Max AST Depth: {}", ctx.ast_depth()));
        lines.push(format!("Loop unrolling: {}", ctx.add_unrolls()));
        lines.push(format!("Cost function: {}", ctx.cost_function()));
        lines.push(format!("Max AST Depth: {}", ctx.ast_depth()));
        lines.join("\n") + "\n"
      }));
  args.output_summary.map(|location| {
    workflow.add_task(WriteSummary::new(location, vec!(args.extractor.tag())));
  });

  workflow.execute();

  println!("Elaenia completed in {}ms", workflow.context().total_elapsed_time().as_millis());
  println!("Verified: {}", workflow.context().is_verified());
}

fn if_sketch_success<'a, T: Task<ElaeniaContext> + 'static>(task: T)
      -> PredicateTask<'a, ElaeniaContext> {
  PredicateTask::new(&|context: &ElaeniaContext| { context.sketch_succeeded() }, Box::new(task))
}

fn if_verified<'a, T: Task<ElaeniaContext> + 'static>(task: T)
      -> PredicateTask<'a, ElaeniaContext> {
  PredicateTask::new(&|context: &ElaeniaContext| { context.is_verified() }, Box::new(task))
}
