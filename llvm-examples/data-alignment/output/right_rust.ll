; ModuleID = 'right.59b4154acb9ecd45-cgu.0'
source_filename = "right.59b4154acb9ecd45-cgu.0"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@alloc_9145327e5a54bbfe006b4c2d25b2b018 = private unnamed_addr constant [38 x i8] c"llvm-examples/data-alignment/right.rs\00", align 1
@alloc_6f6e251c8165b2b3ad25bd67f27acacb = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_9145327e5a54bbfe006b4c2d25b2b018, [16 x i8] c"%\00\00\00\00\00\00\00\08\00\00\00\0C\00\00\00" }>, align 8
@alloc_1bf2cf61defaafc9f0504ef757ac99a0 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_9145327e5a54bbfe006b4c2d25b2b018, [16 x i8] c"%\00\00\00\00\00\00\00\09\00\00\00\11\00\00\00" }>, align 8
@alloc_da0ec900e69fa7968e3dc4ecc9ad09fe = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_9145327e5a54bbfe006b4c2d25b2b018, [16 x i8] c"%\00\00\00\00\00\00\00\0A\00\00\00\11\00\00\00" }>, align 8
@alloc_a3a020ade956c011435281cc89003ae5 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_9145327e5a54bbfe006b4c2d25b2b018, [16 x i8] c"%\00\00\00\00\00\00\00\0C\00\00\00\0D\00\00\00" }>, align 8

; Function Attrs: nounwind nonlazybind uwtable
define void @right(i32 %x) unnamed_addr #0 !dbg !7 {
start:
  %x.dbg.spill = alloca [4 x i8], align 4
  %w = alloca [4 x i8], align 4
  %z = alloca [4 x i8], align 4
  %y = alloca [4 x i8], align 4
  store i32 %x, ptr %x.dbg.spill, align 4
    #dbg_declare(ptr %x.dbg.spill, !14, !DIExpression(), !22)
    #dbg_declare(ptr %y, !15, !DIExpression(), !23)
    #dbg_declare(ptr %z, !17, !DIExpression(), !24)
    #dbg_declare(ptr %w, !19, !DIExpression(), !25)
  store i32 %x, ptr %y, align 4, !dbg !26
  store i32 16, ptr %z, align 4, !dbg !27
  store i32 0, ptr %w, align 4, !dbg !28
  br label %bb1, !dbg !29

bb1:                                              ; preds = %bb9, %start
  %_6 = load i32, ptr %y, align 4, !dbg !30
  %_5 = icmp sgt i32 %_6, 4, !dbg !30
  br i1 %_5, label %bb2, label %loop.exit.guard, !dbg !30

bb10:                                             ; preds = %loop.exit.guard
  ret void, !dbg !31

bb2:                                              ; preds = %bb1
  %_9 = load i32, ptr %w, align 4, !dbg !33
  %_12 = icmp eq i32 %_9, -2147483648, !dbg !33
  %_13 = and i1 false, %_12, !dbg !33
  br i1 %_13, label %loop.exit.guard, label %bb4, !dbg !33

bb4:                                              ; preds = %bb2
  %_8 = srem i32 %_9, 3, !dbg !33
  %_7 = icmp eq i32 %_8, 0, !dbg !33
  br i1 %_7, label %bb5, label %bb8, !dbg !33

panic:                                            ; preds = %loop.exit.guard4
; call core::panicking::panic_const::panic_const_rem_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_rem_overflow(ptr align 8 @alloc_6f6e251c8165b2b3ad25bd67f27acacb) #3, !dbg !33
  unreachable, !dbg !33

bb8:                                              ; preds = %bb7, %bb4
  %_18 = load i32, ptr %w, align 4, !dbg !34
  %0 = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %_18, i32 1), !dbg !34
  %_19.0 = extractvalue { i32, i1 } %0, 0, !dbg !34
  %_19.1 = extractvalue { i32, i1 } %0, 1, !dbg !34
  br i1 %_19.1, label %loop.exit.guard, label %bb9, !dbg !34

bb5:                                              ; preds = %bb4
  %_14 = load i32, ptr %z, align 4, !dbg !35
  %1 = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %_14, i32 2), !dbg !35
  %_15.0 = extractvalue { i32, i1 } %1, 0, !dbg !35
  %_15.1 = extractvalue { i32, i1 } %1, 1, !dbg !35
  br i1 %_15.1, label %loop.exit.guard, label %bb6, !dbg !35

bb6:                                              ; preds = %bb5
  store i32 %_15.0, ptr %z, align 4, !dbg !36
  %_16 = load i32, ptr %y, align 4, !dbg !37
  %2 = call { i32, i1 } @llvm.ssub.with.overflow.i32(i32 %_16, i32 1), !dbg !37
  %_17.0 = extractvalue { i32, i1 } %2, 0, !dbg !37
  %_17.1 = extractvalue { i32, i1 } %2, 1, !dbg !37
  br i1 %_17.1, label %loop.exit.guard, label %bb7, !dbg !37

panic1:                                           ; preds = %loop.exit.guard5
; call core::panicking::panic_const::panic_const_mul_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(ptr align 8 @alloc_1bf2cf61defaafc9f0504ef757ac99a0) #3, !dbg !35
  unreachable, !dbg !35

bb7:                                              ; preds = %bb6
  store i32 %_17.0, ptr %y, align 4, !dbg !38
  br label %bb8, !dbg !39

panic2:                                           ; preds = %loop.exit.guard6
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_da0ec900e69fa7968e3dc4ecc9ad09fe) #3, !dbg !37
  unreachable, !dbg !37

bb9:                                              ; preds = %bb8
  store i32 %_19.0, ptr %w, align 4, !dbg !40
  br label %bb1, !dbg !29

panic3:                                           ; preds = %loop.exit.guard6
; call core::panicking::panic_const::panic_const_add_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8 @alloc_a3a020ade956c011435281cc89003ae5) #3, !dbg !34
  unreachable, !dbg !34

loop.exit.guard:                                  ; preds = %bb8, %bb6, %bb5, %bb2, %bb1
  %Guard.bb10 = phi i1 [ true, %bb1 ], [ false, %bb2 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb8 ]
  %Guard.panic = phi i1 [ false, %bb1 ], [ true, %bb2 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb8 ]
  %Guard.panic1 = phi i1 [ false, %bb1 ], [ false, %bb2 ], [ true, %bb5 ], [ false, %bb6 ], [ false, %bb8 ]
  %Guard.panic2 = phi i1 [ false, %bb1 ], [ false, %bb2 ], [ false, %bb5 ], [ true, %bb6 ], [ false, %bb8 ]
  br i1 %Guard.bb10, label %bb10, label %loop.exit.guard4

loop.exit.guard4:                                 ; preds = %loop.exit.guard
  br i1 %Guard.panic, label %panic, label %loop.exit.guard5

loop.exit.guard5:                                 ; preds = %loop.exit.guard4
  br i1 %Guard.panic1, label %panic1, label %loop.exit.guard6

loop.exit.guard6:                                 ; preds = %loop.exit.guard5
  br i1 %Guard.panic2, label %panic2, label %panic3
}

; core::panicking::panic_const::panic_const_rem_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_rem_overflow(ptr align 8) unnamed_addr #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #2

; core::panicking::panic_const::panic_const_mul_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(ptr align 8) unnamed_addr #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.ssub.with.overflow.i32(i32, i32) #2

; core::panicking::panic_const::panic_const_sub_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8) unnamed_addr #1

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32) #2

; core::panicking::panic_const::panic_const_add_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8) unnamed_addr #1

attributes #0 = { nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { cold noinline noreturn nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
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
!6 = !DIFile(filename: "llvm-examples/data-alignment/right.rs/@/right.59b4154acb9ecd45-cgu.0", directory: "/kestrel")
!7 = distinct !DISubprogram(name: "right", scope: !9, file: !8, line: 2, type: !10, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !5, templateParams: !21, retainedNodes: !13)
!8 = !DIFile(filename: "llvm-examples/data-alignment/right.rs", directory: "/kestrel", checksumkind: CSK_MD5, checksum: "dcc3f957bb6117b817bac4a54640e68b")
!9 = !DINamespace(name: "right", scope: null)
!10 = !DISubroutineType(types: !11)
!11 = !{null, !12}
!12 = !DIBasicType(name: "i32", size: 32, encoding: DW_ATE_signed)
!13 = !{!14, !15, !17, !19}
!14 = !DILocalVariable(name: "x", arg: 1, scope: !7, file: !8, line: 2, type: !12)
!15 = !DILocalVariable(name: "y", scope: !16, file: !8, line: 3, type: !12, align: 32)
!16 = distinct !DILexicalBlock(scope: !7, file: !8, line: 3, column: 5)
!17 = !DILocalVariable(name: "z", scope: !18, file: !8, line: 4, type: !12, align: 32)
!18 = distinct !DILexicalBlock(scope: !16, file: !8, line: 4, column: 5)
!19 = !DILocalVariable(name: "w", scope: !20, file: !8, line: 5, type: !12, align: 32)
!20 = distinct !DILexicalBlock(scope: !18, file: !8, line: 5, column: 5)
!21 = !{}
!22 = !DILocation(line: 2, column: 14, scope: !7)
!23 = !DILocation(line: 3, column: 9, scope: !16)
!24 = !DILocation(line: 4, column: 9, scope: !18)
!25 = !DILocation(line: 5, column: 9, scope: !20)
!26 = !DILocation(line: 3, column: 17, scope: !7)
!27 = !DILocation(line: 4, column: 17, scope: !16)
!28 = !DILocation(line: 5, column: 17, scope: !18)
!29 = !DILocation(line: 7, column: 5, scope: !20)
!30 = !DILocation(line: 7, column: 11, scope: !20)
!31 = !DILocation(line: 14, column: 2, scope: !32)
!32 = !DILexicalBlockFile(scope: !7, file: !8, discriminator: 0)
!33 = !DILocation(line: 8, column: 12, scope: !20)
!34 = !DILocation(line: 12, column: 13, scope: !20)
!35 = !DILocation(line: 9, column: 17, scope: !20)
!36 = !DILocation(line: 9, column: 13, scope: !20)
!37 = !DILocation(line: 10, column: 17, scope: !20)
!38 = !DILocation(line: 10, column: 13, scope: !20)
!39 = !DILocation(line: 8, column: 9, scope: !20)
!40 = !DILocation(line: 12, column: 9, scope: !20)
