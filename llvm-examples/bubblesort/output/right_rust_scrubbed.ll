; ModuleID = 'right.59b4154acb9ecd45-cgu.0'
source_filename = "right.59b4154acb9ecd45-cgu.0"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@alloc_ea4d054be0d9a3464770d70d8a04499f = private unnamed_addr constant [34 x i8] c"llvm-examples/bubblesort/right.rs\00", align 1
@alloc_34f116951b3139e0475b22d64721cd95 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0F\00\00\00\0D\00\00\00" }>, align 8
@alloc_be3df31bfac85ed52922cd5732d661a4 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\08\00\00\00\12\00\00\00" }>, align 8
@alloc_d10824f57abd82b96f74d8a998900e37 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\08\00\00\00\10\00\00\00" }>, align 8
@alloc_c1472aaa99a0c9e01c4370a339afe9b1 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\08\00\00\00\1B\00\00\00" }>, align 8
@alloc_b306f3c5835633be8c030b2750cb09fc = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\09\00\00\00\1C\00\00\00" }>, align 8
@alloc_4f931d104c31d01a560c19bd84f5d18a = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0A\00\00\00\1A\00\00\00" }>, align 8
@alloc_a026c78e675b1169ca6570e96453f0ba = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0A\00\00\00\18\00\00\00" }>, align 8
@alloc_991cfbf1566089e55fc7fedefbf4d17b = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0A\00\00\00\11\00\00\00" }>, align 8
@alloc_fdc502087845ea559e5dc1b3482c0afa = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0B\00\00\00\13\00\00\00" }>, align 8
@alloc_a660e85f91318953292432dd99f84179 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0B\00\00\00\11\00\00\00" }>, align 8
@alloc_67f55a38de7b934450274c42c32973d8 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_ea4d054be0d9a3464770d70d8a04499f, [16 x i8] c"!\00\00\00\00\00\00\00\0D\00\00\00\11\00\00\00" }>, align 8

; Function Attrs: nounwind nonlazybind uwtable
define void @right(ptr align 4 %a) unnamed_addr #0 !dbg !7 {
start:
  %temp.dbg.spill = alloca [4 x i8], align 4
  %n.dbg.spill = alloca [8 x i8], align 8
  %a.dbg.spill = alloca [8 x i8], align 8
  %j = alloca [8 x i8], align 8
  %i = alloca [8 x i8], align 8
  store ptr %a, ptr %a.dbg.spill, align 8
  call void @llvm.dbg.declare(metadata ptr %a.dbg.spill, metadata !18, metadata !DIExpression()), !dbg !29
  call void @llvm.dbg.declare(metadata ptr %i, metadata !22, metadata !DIExpression()), !dbg !30
  call void @llvm.dbg.declare(metadata ptr %j, metadata !24, metadata !DIExpression()), !dbg !31
  store i64 10, ptr %n.dbg.spill, align 8, !dbg !32
  call void @llvm.dbg.declare(metadata ptr %n.dbg.spill, metadata !19, metadata !DIExpression()), !dbg !33
  store i64 0, ptr %i, align 8, !dbg !34
  br label %bb1, !dbg !35

bb1:                                              ; preds = %bb19, %start
  %_5 = load i64, ptr %i, align 8, !dbg !36
  %_4 = icmp ult i64 %_5, 10, !dbg !36
  br i1 %_4, label %bb2, label %loop.exit.guard, !dbg !36

bb20:                                             ; preds = %loop.exit.guard
  ret void, !dbg !37

bb2:                                              ; preds = %bb1
  store i64 9, ptr %j, align 8, !dbg !39
  br label %bb4, !dbg !40

bb4:                                              ; preds = %bb17, %bb2
  %_9 = load i64, ptr %j, align 8, !dbg !41
  %_10 = load i64, ptr %i, align 8, !dbg !42
  %_8 = icmp ugt i64 %_9, %_10, !dbg !41
  br i1 %_8, label %bb5, label %loop.exit.guard21, !dbg !41

bb18:                                             ; preds = %loop.exit.guard21
  %_36 = load i64, ptr %i, align 8, !dbg !43
  %_37.0 = add i64 %_36, 1, !dbg !43
  %_37.1 = icmp ult i64 %_37.0, %_36, !dbg !43
  br i1 %_37.1, label %loop.exit.guard, label %bb19, !dbg !43

bb5:                                              ; preds = %bb4
  %_14 = load i64, ptr %j, align 8, !dbg !44
  %_15.0 = sub i64 %_14, 1, !dbg !44
  %_15.1 = icmp ult i64 %_14, 1, !dbg !44
  br i1 %_15.1, label %loop.exit.guard21, label %bb6, !dbg !44

bb19:                                             ; preds = %bb18
  store i64 %_37.0, ptr %i, align 8, !dbg !45
  br label %bb1, !dbg !35

panic:                                            ; preds = %loop.exit.guard11
; call core::panicking::panic_const::panic_const_add_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8 @alloc_34f116951b3139e0475b22d64721cd95) #3, !dbg !43
  unreachable, !dbg !43

bb6:                                              ; preds = %bb5
  %_16 = icmp ult i64 %_15.0, 10, !dbg !46
  br i1 %_16, label %bb7, label %loop.exit.guard21, !dbg !46

panic1:                                           ; preds = %loop.exit.guard12
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_be3df31bfac85ed52922cd5732d661a4) #3, !dbg !44
  unreachable, !dbg !44

bb7:                                              ; preds = %bb6
  %0 = getelementptr inbounds float, ptr %a, i64 %_15.0, !dbg !46
  %_12 = load float, ptr %0, align 4, !dbg !46
  %_18 = load i64, ptr %j, align 8, !dbg !47
  %_19 = icmp ult i64 %_18, 10, !dbg !48
  br i1 %_19, label %bb8, label %loop.exit.guard21, !dbg !48

panic2:                                           ; preds = %loop.exit.guard13
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_15.0.moved, i64 10, ptr align 8 @alloc_d10824f57abd82b96f74d8a998900e37) #3, !dbg !46
  unreachable, !dbg !46

bb8:                                              ; preds = %bb7
  %1 = getelementptr inbounds float, ptr %a, i64 %_18, !dbg !48
  %_17 = load float, ptr %1, align 4, !dbg !48
  %_11 = fcmp ogt float %_12, %_17, !dbg !46
  br i1 %_11, label %bb9, label %bb16, !dbg !46

panic3:                                           ; preds = %loop.exit.guard14
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_18.moved, i64 10, ptr align 8 @alloc_c1472aaa99a0c9e01c4370a339afe9b1) #3, !dbg !48
  unreachable, !dbg !48

bb16:                                             ; preds = %bb15, %bb8
  %_34 = load i64, ptr %j, align 8, !dbg !49
  %_35.0 = sub i64 %_34, 1, !dbg !49
  %_35.1 = icmp ult i64 %_34, 1, !dbg !49
  br i1 %_35.1, label %loop.exit.guard21, label %bb17, !dbg !49

bb9:                                              ; preds = %bb8
  %_21 = load i64, ptr %j, align 8, !dbg !50
  %_22 = icmp ult i64 %_21, 10, !dbg !51
  br i1 %_22, label %bb10, label %loop.exit.guard21, !dbg !51

bb10:                                             ; preds = %bb9
  %2 = getelementptr inbounds float, ptr %a, i64 %_21, !dbg !51
  %temp = load float, ptr %2, align 4, !dbg !51
  store float %temp, ptr %temp.dbg.spill, align 4, !dbg !51
  call void @llvm.dbg.declare(metadata ptr %temp.dbg.spill, metadata !26, metadata !DIExpression()), !dbg !52
  %_25 = load i64, ptr %j, align 8, !dbg !53
  %_26.0 = sub i64 %_25, 1, !dbg !53
  %_26.1 = icmp ult i64 %_25, 1, !dbg !53
  br i1 %_26.1, label %loop.exit.guard21, label %bb11, !dbg !53

panic4:                                           ; preds = %loop.exit.guard15
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_21.moved, i64 10, ptr align 8 @alloc_b306f3c5835633be8c030b2750cb09fc) #3, !dbg !51
  unreachable, !dbg !51

bb11:                                             ; preds = %bb10
  %_27 = icmp ult i64 %_26.0, 10, !dbg !54
  br i1 %_27, label %bb12, label %loop.exit.guard21, !dbg !54

panic5:                                           ; preds = %loop.exit.guard16
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_4f931d104c31d01a560c19bd84f5d18a) #3, !dbg !53
  unreachable, !dbg !53

bb12:                                             ; preds = %bb11
  %3 = getelementptr inbounds float, ptr %a, i64 %_26.0, !dbg !54
  %_23 = load float, ptr %3, align 4, !dbg !54
  %_28 = load i64, ptr %j, align 8, !dbg !55
  %_29 = icmp ult i64 %_28, 10, !dbg !56
  br i1 %_29, label %bb13, label %loop.exit.guard21, !dbg !56

panic6:                                           ; preds = %loop.exit.guard17
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_26.0.moved, i64 10, ptr align 8 @alloc_a026c78e675b1169ca6570e96453f0ba) #3, !dbg !54
  unreachable, !dbg !54

bb13:                                             ; preds = %bb12
  %4 = getelementptr inbounds float, ptr %a, i64 %_28, !dbg !56
  store float %_23, ptr %4, align 4, !dbg !56
  %_31 = load i64, ptr %j, align 8, !dbg !57
  %_32.0 = sub i64 %_31, 1, !dbg !57
  %_32.1 = icmp ult i64 %_31, 1, !dbg !57
  br i1 %_32.1, label %loop.exit.guard21, label %bb14, !dbg !57

panic7:                                           ; preds = %loop.exit.guard18
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_28.moved, i64 10, ptr align 8 @alloc_991cfbf1566089e55fc7fedefbf4d17b) #3, !dbg !56
  unreachable, !dbg !56

bb14:                                             ; preds = %bb13
  %_33 = icmp ult i64 %_32.0, 10, !dbg !58
  br i1 %_33, label %bb15, label %loop.exit.guard21, !dbg !58

panic8:                                           ; preds = %loop.exit.guard19
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_fdc502087845ea559e5dc1b3482c0afa) #3, !dbg !57
  unreachable, !dbg !57

bb15:                                             ; preds = %bb14
  %5 = getelementptr inbounds float, ptr %a, i64 %_32.0, !dbg !58
  store float %temp, ptr %5, align 4, !dbg !58
  br label %bb16, !dbg !59

panic9:                                           ; preds = %loop.exit.guard20
; call core::panicking::panic_bounds_check
  call void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64 %_32.0.moved, i64 10, ptr align 8 @alloc_a660e85f91318953292432dd99f84179) #3, !dbg !58
  unreachable, !dbg !58

bb17:                                             ; preds = %bb16
  store i64 %_35.0, ptr %j, align 8, !dbg !60
  br label %bb4, !dbg !40

panic10:                                          ; preds = %loop.exit.guard20
; call core::panicking::panic_const::panic_const_sub_overflow
  call void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8 @alloc_67f55a38de7b934450274c42c32973d8) #3, !dbg !49
  unreachable, !dbg !49

loop.exit.guard:                                  ; preds = %loop.exit.guard21, %bb18, %bb1
  %_32.0.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_32.0.moved.moved, %loop.exit.guard21 ]
  %_28.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_28.moved.moved, %loop.exit.guard21 ]
  %_26.0.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_26.0.moved.moved, %loop.exit.guard21 ]
  %_21.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_21.moved.moved, %loop.exit.guard21 ]
  %_18.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_18.moved.moved, %loop.exit.guard21 ]
  %_15.0.moved = phi i64 [ poison, %bb1 ], [ poison, %bb18 ], [ %_15.0.moved.moved, %loop.exit.guard21 ]
  %Guard.bb20 = phi i1 [ true, %bb1 ], [ false, %bb18 ], [ %Guard.bb20.moved, %loop.exit.guard21 ]
  %Guard.panic = phi i1 [ false, %bb1 ], [ true, %bb18 ], [ %Guard.panic.moved, %loop.exit.guard21 ]
  %Guard.panic1 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic1.moved, %loop.exit.guard21 ]
  %Guard.panic2 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic2.moved, %loop.exit.guard21 ]
  %Guard.panic3 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic3.moved, %loop.exit.guard21 ]
  %Guard.panic4 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic4.moved, %loop.exit.guard21 ]
  %Guard.panic5 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic5.moved, %loop.exit.guard21 ]
  %Guard.panic6 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic6.moved, %loop.exit.guard21 ]
  %Guard.panic7 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic7.moved, %loop.exit.guard21 ]
  %Guard.panic8 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic8.moved, %loop.exit.guard21 ]
  %Guard.panic9 = phi i1 [ false, %bb1 ], [ false, %bb18 ], [ %Guard.panic9.moved, %loop.exit.guard21 ]
  br i1 %Guard.bb20, label %bb20, label %loop.exit.guard11

loop.exit.guard11:                                ; preds = %loop.exit.guard
  br i1 %Guard.panic, label %panic, label %loop.exit.guard12

loop.exit.guard12:                                ; preds = %loop.exit.guard11
  br i1 %Guard.panic1, label %panic1, label %loop.exit.guard13

loop.exit.guard13:                                ; preds = %loop.exit.guard12
  br i1 %Guard.panic2, label %panic2, label %loop.exit.guard14

loop.exit.guard14:                                ; preds = %loop.exit.guard13
  br i1 %Guard.panic3, label %panic3, label %loop.exit.guard15

loop.exit.guard15:                                ; preds = %loop.exit.guard14
  br i1 %Guard.panic4, label %panic4, label %loop.exit.guard16

loop.exit.guard16:                                ; preds = %loop.exit.guard15
  br i1 %Guard.panic5, label %panic5, label %loop.exit.guard17

loop.exit.guard17:                                ; preds = %loop.exit.guard16
  br i1 %Guard.panic6, label %panic6, label %loop.exit.guard18

loop.exit.guard18:                                ; preds = %loop.exit.guard17
  br i1 %Guard.panic7, label %panic7, label %loop.exit.guard19

loop.exit.guard19:                                ; preds = %loop.exit.guard18
  br i1 %Guard.panic8, label %panic8, label %loop.exit.guard20

loop.exit.guard20:                                ; preds = %loop.exit.guard19
  br i1 %Guard.panic9, label %panic9, label %panic10

loop.exit.guard21:                                ; preds = %bb16, %bb14, %bb13, %bb12, %bb11, %bb10, %bb9, %bb7, %bb6, %bb5, %bb4
  %Guard.panic9.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ true, %bb14 ], [ false, %bb16 ]
  %Guard.panic8.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ true, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic7.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ true, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic6.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ true, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic5.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ true, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic4.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ true, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic3.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ true, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic2.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ true, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic1.moved = phi i1 [ poison, %bb4 ], [ true, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.panic.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %Guard.bb20.moved = phi i1 [ poison, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  %_15.0.moved.moved = phi i64 [ poison, %bb4 ], [ %_15.0, %bb5 ], [ %_15.0, %bb6 ], [ %_15.0, %bb7 ], [ %_15.0, %bb9 ], [ %_15.0, %bb10 ], [ %_15.0, %bb11 ], [ %_15.0, %bb12 ], [ %_15.0, %bb13 ], [ %_15.0, %bb14 ], [ %_15.0, %bb16 ]
  %_18.moved.moved = phi i64 [ poison, %bb4 ], [ poison, %bb5 ], [ poison, %bb6 ], [ %_18, %bb7 ], [ %_18, %bb9 ], [ %_18, %bb10 ], [ %_18, %bb11 ], [ %_18, %bb12 ], [ %_18, %bb13 ], [ %_18, %bb14 ], [ %_18, %bb16 ]
  %_21.moved.moved = phi i64 [ poison, %bb4 ], [ poison, %bb5 ], [ poison, %bb6 ], [ poison, %bb7 ], [ %_21, %bb9 ], [ %_21, %bb10 ], [ %_21, %bb11 ], [ %_21, %bb12 ], [ %_21, %bb13 ], [ %_21, %bb14 ], [ poison, %bb16 ]
  %_26.0.moved.moved = phi i64 [ poison, %bb4 ], [ poison, %bb5 ], [ poison, %bb6 ], [ poison, %bb7 ], [ poison, %bb9 ], [ %_26.0, %bb10 ], [ %_26.0, %bb11 ], [ %_26.0, %bb12 ], [ %_26.0, %bb13 ], [ %_26.0, %bb14 ], [ poison, %bb16 ]
  %_28.moved.moved = phi i64 [ poison, %bb4 ], [ poison, %bb5 ], [ poison, %bb6 ], [ poison, %bb7 ], [ poison, %bb9 ], [ poison, %bb10 ], [ poison, %bb11 ], [ %_28, %bb12 ], [ %_28, %bb13 ], [ %_28, %bb14 ], [ poison, %bb16 ]
  %_32.0.moved.moved = phi i64 [ poison, %bb4 ], [ poison, %bb5 ], [ poison, %bb6 ], [ poison, %bb7 ], [ poison, %bb9 ], [ poison, %bb10 ], [ poison, %bb11 ], [ poison, %bb12 ], [ %_32.0, %bb13 ], [ %_32.0, %bb14 ], [ poison, %bb16 ]
  %Guard.bb18 = phi i1 [ true, %bb4 ], [ false, %bb5 ], [ false, %bb6 ], [ false, %bb7 ], [ false, %bb9 ], [ false, %bb10 ], [ false, %bb11 ], [ false, %bb12 ], [ false, %bb13 ], [ false, %bb14 ], [ false, %bb16 ]
  br i1 %Guard.bb18, label %bb18, label %loop.exit.guard
}

; core::panicking::panic_const::panic_const_add_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(ptr align 8) unnamed_addr #1

; core::panicking::panic_const::panic_const_sub_overflow
; Function Attrs: cold noinline noreturn nounwind nonlazybind uwtable
declare void @_RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(ptr align 8) unnamed_addr #1

; core::panicking::panic_bounds_check
; Function Attrs: cold minsize noinline noreturn nounwind nonlazybind optsize uwtable
declare void @_RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(i64, i64, ptr align 8) unnamed_addr #2

attributes #0 = { nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { cold noinline noreturn nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #2 = { cold minsize noinline noreturn nounwind nonlazybind optsize uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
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
!6 = !DIFile(filename: "llvm-examples/bubblesort/right.rs/@/right.59b4154acb9ecd45-cgu.0", directory: "/kestrel")
!7 = distinct !DISubprogram(name: "right", scope: !9, file: !8, line: 2, type: !10, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !5, templateParams: !28, retainedNodes: !17)
!8 = !DIFile(filename: "llvm-examples/bubblesort/right.rs", directory: "/kestrel", checksumkind: CSK_MD5, checksum: "d58b3f2930bba9a7e84e62482eaad645")
!9 = !DINamespace(name: "right", scope: null)
!10 = !DISubroutineType(types: !11)
!11 = !{null, !12}
!12 = !DIDerivedType(tag: DW_TAG_pointer_type, name: "&mut [f32; 10]", baseType: !13, size: 64, align: 64, dwarfAddressSpace: 0)
!13 = !DICompositeType(tag: DW_TAG_array_type, baseType: !14, size: 320, align: 32, elements: !15)
!14 = !DIBasicType(name: "f32", size: 32, encoding: DW_ATE_float)
!15 = !{!16}
!16 = !DISubrange(count: 10, lowerBound: 0)
!17 = !{!18, !19, !22, !24, !26}
!18 = !DILocalVariable(name: "a", arg: 1, scope: !7, file: !8, line: 2, type: !12)
!19 = !DILocalVariable(name: "n", scope: !20, file: !8, line: 3, type: !21, align: 64)
!20 = distinct !DILexicalBlock(scope: !7, file: !8, line: 3, column: 5)
!21 = !DIBasicType(name: "usize", size: 64, encoding: DW_ATE_unsigned)
!22 = !DILocalVariable(name: "i", scope: !23, file: !8, line: 4, type: !21, align: 64)
!23 = distinct !DILexicalBlock(scope: !20, file: !8, line: 4, column: 5)
!24 = !DILocalVariable(name: "j", scope: !25, file: !8, line: 6, type: !21, align: 64)
!25 = distinct !DILexicalBlock(scope: !23, file: !8, line: 6, column: 9)
!26 = !DILocalVariable(name: "temp", scope: !27, file: !8, line: 9, type: !14, align: 32)
!27 = distinct !DILexicalBlock(scope: !25, file: !8, line: 9, column: 17)
!28 = !{}
!29 = !DILocation(line: 2, column: 14, scope: !7)
!30 = !DILocation(line: 4, column: 9, scope: !23)
!31 = !DILocation(line: 6, column: 13, scope: !25)
!32 = !DILocation(line: 3, column: 13, scope: !7)
!33 = !DILocation(line: 3, column: 9, scope: !20)
!34 = !DILocation(line: 4, column: 17, scope: !20)
!35 = !DILocation(line: 5, column: 5, scope: !23)
!36 = !DILocation(line: 5, column: 11, scope: !23)
!37 = !DILocation(line: 17, column: 2, scope: !38)
!38 = !DILexicalBlockFile(scope: !7, file: !8, discriminator: 0)
!39 = !DILocation(line: 6, column: 21, scope: !23)
!40 = !DILocation(line: 7, column: 9, scope: !25)
!41 = !DILocation(line: 7, column: 15, scope: !25)
!42 = !DILocation(line: 7, column: 19, scope: !25)
!43 = !DILocation(line: 15, column: 13, scope: !25)
!44 = !DILocation(line: 8, column: 18, scope: !25)
!45 = !DILocation(line: 15, column: 9, scope: !25)
!46 = !DILocation(line: 8, column: 16, scope: !25)
!47 = !DILocation(line: 8, column: 29, scope: !25)
!48 = !DILocation(line: 8, column: 27, scope: !25)
!49 = !DILocation(line: 13, column: 17, scope: !25)
!50 = !DILocation(line: 9, column: 30, scope: !25)
!51 = !DILocation(line: 9, column: 28, scope: !25)
!52 = !DILocation(line: 9, column: 21, scope: !27)
!53 = !DILocation(line: 10, column: 26, scope: !27)
!54 = !DILocation(line: 10, column: 24, scope: !27)
!55 = !DILocation(line: 10, column: 19, scope: !27)
!56 = !DILocation(line: 10, column: 17, scope: !27)
!57 = !DILocation(line: 11, column: 19, scope: !27)
!58 = !DILocation(line: 11, column: 17, scope: !27)
!59 = !DILocation(line: 8, column: 13, scope: !25)
!60 = !DILocation(line: 13, column: 13, scope: !25)

declare void @llvm.dbg.declare(metadata, metadata, metadata)
