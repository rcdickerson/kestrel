use crate::crel::ast::*;
use crate::crel::visitor::*;

pub struct RemoveBreaks {
  count: usize,
}

impl RemoveBreaks {
  pub fn new() -> Self {
    RemoveBreaks { count: 0 }
  }
}

impl CRelVisitor for RemoveBreaks {
  fn visit_statement(&mut self, statement: &mut Statement) {
    let flag = match statement {
      Statement::While{condition, body: Some(body), ..} if breaks(body) => {
        let flag = format!("break_flag{}", self.count);
        self.count += 1;
        *condition = Box::new(Expression::Binop {
          lhs: condition.clone(),
          rhs: Box::new(not_set(&flag)),
          op: BinaryOp::And,
        });
        *body = Box::new(set_flag(body, &flag));
        flag
      },
      _ => return,
    };
    let declaration = BlockItem::Declaration(Declaration {
      specifiers: vec!(DeclarationSpecifier::TypeSpecifier(Type::Int)),
      declarator: Declarator::Identifier{name: flag},
      initializer: Some(Initializer::Expression(Expression::ConstInt(0))),
    });
    *statement = Statement::Compound(vec!(declaration, BlockItem::Statement(statement.clone())));
  }
}

impl CRel {
  pub fn remove_breaks(&mut self) {
    self.walk(&mut RemoveBreaks::new());
  }
}

fn breaks(stmt: &Statement) -> bool {
  match stmt {
    Statement::Break => true,
    Statement::Compound(items) => items.iter().any(item_breaks),
    Statement::If{then, els, ..} => {
      breaks(then) || els.as_ref().map_or(false, |els| breaks(els))
    },
    _ => false,
  }
}

fn item_breaks(item: &BlockItem) -> bool {
  match item {
    BlockItem::Statement(stmt) => breaks(stmt),
    BlockItem::Declaration(_) => false,
  }
}

fn set_flag(stmt: &Statement, flag: &String) -> Statement {
  match stmt {
    Statement::Break => Statement::Expression(Box::new(Expression::Binop {
      lhs: Box::new(Expression::Identifier{name: flag.clone()}),
      rhs: Box::new(Expression::ConstInt(1)),
      op: BinaryOp::Assign,
    })),
    Statement::Compound(items) => Statement::Compound(set_flag_items(items, flag)),
    Statement::If{condition, then, els} => Statement::If {
      condition: condition.clone(),
      then: Box::new(set_flag(then, flag)),
      els: els.as_ref().map(|els| Box::new(set_flag(els, flag))),
    },
    _ => stmt.clone(),
  }
}

fn set_flag_items(items: &[BlockItem], flag: &String) -> Vec<BlockItem> {
  match items.iter().position(item_breaks) {
    None => items.to_vec(),
    Some(i) => {
      let mut new_items = items[..i].to_vec();
      if let BlockItem::Statement(stmt) = &items[i] {
        new_items.push(BlockItem::Statement(set_flag(stmt, flag)));
      }
      if i + 1 < items.len() {
        new_items.push(BlockItem::Statement(Statement::If {
          condition: Box::new(not_set(flag)),
          then: Box::new(Statement::Compound(set_flag_items(&items[i + 1..], flag))),
          els: None,
        }));
      }
      new_items
    },
  }
}

fn not_set(flag: &String) -> Expression {
  Expression::Unop {
    expr: Box::new(Expression::Identifier{name: flag.clone()}),
    op: UnaryOp::Not,
  }
}
