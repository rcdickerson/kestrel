; ModuleID = 'right.59b4154acb9ecd45-cgu.0'
source_filename = "right.59b4154acb9ecd45-cgu.0"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@alloc_0a26641f01b909b1bcb4846ddacf2dea = private unnamed_addr constant [37 x i8] c"llvm-examples/double-square/right.rs\00", align 1
@alloc_4c064889032aecdd7eb938f0d2b843a2 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0a26641f01b909b1bcb4846ddacf2dea, [16 x i8] c"$\00\00\00\00\00\00\00\03\00\00\00\11\00\00\00" }>, align 8
@alloc_a67e29adf6a66efea0f5854ca0e759d3 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0a26641f01b909b1bcb4846ddacf2dea, [16 x i8] c"$\00\00\00\00\00\00\00\06\00\00\00\0D\00\00\00" }>, align 8
@alloc_23096a9f68e7ede8cb6db28b098d0be3 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_0a26641f01b909b1bcb4846ddacf2dea, [16 x i8] c"$\00\00\00\00\00\00\00\07\00\00\00\0D\00\00\00" }>, align 8

; Function Attrs: nounwind nonlazybind uwtable
define void @right(i32 %x) unnamed_addr #0 !dbg !7 {
start:
  %x.dbg.spill = alloca [4 x i8], align 4
  %y = alloca [4 x i8], align 4
  %z = alloca [4 x i8], align 4
  store i32 %x, ptr %x.dbg.spill, align 4
    #dbg_declare(ptr %x.dbg.spill, !14, !DIExpression(), !20)
    #dbg_declare(ptr %z, !15, !DIExpression(), !21)
    #dbg_declare(ptr %y, !17, !DIExpression(), !22)
  %0 = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 2, i32 %x), !dbg !23
  %_3.0 = extractvalue { i32, i1 } %0, 0, !dbg !23
  %_3.1 = extractvalue { i32, i1 } %0, 1, !dbg !23
  br i1 %_3.1, label %panic, label %bb1, !dbg !23

bb1:                                              ; preds = %start
  store i32 %_3.0, ptr %z, align 4, !dbg !23
  store i32 0, ptr %y, align 4, !dbg !24
  br label %bb2, !dbg !25

panic:                                            ; preds = %start
; call core::panicking::panic_const::panic_const_mul_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(ptr align 8 @alloc_4c064889032aecdd7eb938f0d2b843a2) #3, !dbg !23
  unreachable, !dbg !23

bb2:                                              ; preds = %bb5, %bb1
  %_6 = load i32, ptr %z, align 4, !dbg !26
  %_5 = icmp sgt i32 %_6, 0, !dbg !26
  br i1 %_5, label %bb3, label %loop.exit.guard, !dbg !26

bb6:                                              ; preds = %loop.exit.guard
  ret void, !dbg !27

bb3:                                              ; preds = %bb2
  %_7 = load i32, ptr %z, align 4, !dbg !29
  %1 = call { i32, i1 } @llvm.ssub.with.overflow.i32(i32 %_7, i32 1), !dbg !29
  %_8.0 = extractvalue { i32, i1 } %1, 0, !dbg !29
  %_8.1 = extractvalue { i32, i1 } %1, 1, !dbg !29
  br i1 %_8.1, label %loop.exit.guard, label %bb4, !dbg !29

bb4:                                              ; preds = %bb3
  store i32 %_8.0, ptr %z, align 4, !dbg !30
  %_9 = load i32, ptr %y, align 4, !dbg !31
  %2 = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %_9, i32 %x), !dbg !31
  %_10.0 = extractvalue { i32, i1 } %2, 0, !dbg !31
  %_10.1 = extractvalue { i32, i1 } %2, 1, !dbg !31
  br i1 %_10.1, label %loop.exit.guard, label %bb5, !dbg !31

panic1:                                           ; preds = %loop.exit.guard3
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_a67e29adf6a66efea0f5854ca0e759d3) #3, !dbg !29
  unreachable, !dbg !29

bb5:                                              ; preds = %bb4
  store i32 %_10.0, ptr %y, align 4, !dbg !32
  br label %bb2, !dbg !25

panic2:                                           ; preds = %loop.exit.guard3
; call core::panicking::panic_const::panic_const_add_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8 @alloc_23096a9f68e7ede8cb6db28b098d0be3) #3, !dbg !31
  unreachable, !dbg !31

loop.exit.guard:                                  ; preds = %bb4, %bb3, %bb2
  %Guard.bb6 = phi i1 [ true, %bb2 ], [ false, %bb3 ], [ false, %bb4 ]
  %Guard.panic1 = phi i1 [ false, %bb2 ], [ true, %bb3 ], [ false, %bb4 ]
  br i1 %Guard.bb6, label %bb6, label %loop.exit.guard3

loop.exit.guard3:                                 ; preds = %loop.exit.guard
  br i1 %Guard.panic1, label %panic1, label %panic2
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #1

; core::panicking::panic_const::panic_const_mul_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(ptr align 8) unnamed_addr #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.ssub.with.overflow.i32(i32, i32) #1

; core::panicking::panic_const::panic_const_sub_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8) unnamed_addr #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32) #1

; core::panicking::panic_const::panic_const_add_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8) unnamed_addr #2

attributes #0 = { nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #2 = { cold noinline noreturn nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #3 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}
!llvm.dbg.cu = !{!5}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 2, !"RtLibUseGOT", i32 1}
!2 = !{i32 7, !"Dwarf Version", i32 4}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{!"rustc version 1.97.0 (2d8144b78 2026-07-07)"}
!5 = distinct !DICompileUnit(language: DW_LANG_Rust, file: !6, producer: "clang LLVM (rustc version 1.97.0 (2d8144b78 2026-07-07))", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!6 = !DIFile(filename: "llvm-examples/double-square/right.rs/@/right.59b4154acb9ecd45-cgu.0", directory: "/kestrel")
!7 = distinct !DISubprogram(name: "right", scope: !9, file: !8, line: 2, type: !10, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !5, templateParams: !19, retainedNodes: !13)
!8 = !DIFile(filename: "llvm-examples/double-square/right.rs", directory: "/kestrel", checksumkind: CSK_MD5, checksum: "37dc145cae0b4dd534cf76bfa59effa3")
!9 = !DINamespace(name: "right", scope: null)
!10 = !DISubroutineType(types: !11)
!11 = !{null, !12}
!12 = !DIBasicType(name: "i32", size: 32, encoding: DW_ATE_signed)
!13 = !{!14, !15, !17}
!14 = !DILocalVariable(name: "x", arg: 1, scope: !7, file: !8, line: 2, type: !12)
!15 = !DILocalVariable(name: "z", scope: !16, file: !8, line: 3, type: !12, align: 32)
!16 = distinct !DILexicalBlock(scope: !7, file: !8, line: 3, column: 5)
!17 = !DILocalVariable(name: "y", scope: !18, file: !8, line: 4, type: !12, align: 32)
!18 = distinct !DILexicalBlock(scope: !16, file: !8, line: 4, column: 5)
!19 = !{}
!20 = !DILocation(line: 2, column: 14, scope: !7)
!21 = !DILocation(line: 3, column: 9, scope: !16)
!22 = !DILocation(line: 4, column: 9, scope: !18)
!23 = !DILocation(line: 3, column: 17, scope: !7)
!24 = !DILocation(line: 4, column: 17, scope: !16)
!25 = !DILocation(line: 5, column: 5, scope: !18)
!26 = !DILocation(line: 5, column: 11, scope: !18)
!27 = !DILocation(line: 9, column: 2, scope: !28)
!28 = !DILexicalBlockFile(scope: !7, file: !8, discriminator: 0)
!29 = !DILocation(line: 6, column: 13, scope: !18)
!30 = !DILocation(line: 6, column: 9, scope: !18)
!31 = !DILocation(line: 7, column: 13, scope: !18)
!32 = !DILocation(line: 7, column: 9, scope: !18)
