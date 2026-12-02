Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import Utf8 Arith.Wf_nat.

From ZTactics Require Import Generic.
Require Import PTS Finite Unfinite OCSet LNSet.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.

Section PTS_Meta.

  Variable S : PTS.type.

  Inductive Sorts :=
  | sorts_arg : S → Sorts
  | sorts_o_kind : Sorts
  | sorts_o_type : Sorts.

  Definition Sorts_eq (x y : Sorts): bool :=
    match x, y with
    | sorts_arg s1, sorts_arg s2 => s1 == s2
    | sorts_o_kind, sorts_o_kind => true
    | sorts_o_type, sorts_o_type => true
    | _, _ => false
    end.

  Lemma Sorts_eqP : Equality.axiom Sorts_eq.
    move=> []; destruct y=> * //=; first [ case_eqp | idtac ]; econstructor; obvious.
  Qed.

  HB.instance Definition _ := hasDecEq.Build Sorts Sorts_eqP.

  Inductive Axioms : Sorts → Sorts → Prop :=
  | ax_arg {s1 s2} : Ax s1 s2 → Axioms (sorts_arg s1) (sorts_arg s2)
  | ax_o           : Axioms sorts_o_type sorts_o_kind.

  Inductive Rules : Sorts → Sorts → Prop :=
  | rl_arg {s1 s2} : Rl s1 s2 → Rules (sorts_arg s1) (sorts_arg s2)
  | rl_index_o_type {s1} : Rules s1 sorts_o_type
  | rl_o_type_index {s1} : Rules sorts_o_type s1
  | rl_ho_o_kind         : Rules sorts_o_kind sorts_o_kind.

  HB.instance Definition PTS_omega := isPTS.Build Sorts Axioms Rules.
End PTS_Meta.

Section PSTO.

Variable V : Generative.type.

(**************************************************************************************************)
(**************************************************************************************************)
(********************************************* SYNTAX *********************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Section PTSO_DEF.

Variable Sorts_arg : PTS.type.

HB.instance Definition _ := PTS_omega Sorts_arg.
Definition Sort : PTS.type := Sorts Sorts_arg.

Inductive Tm : Type :=
  | tm_sort : Sort → Tm
  | tm_bvar : nat  → Tm

  | tm_fvar : ∀ (a : Tm), Annotated V a → Tm
  | tm_cast : Tm → Tm → Tm

  | tm_app  : Tm → Tm  → Tm

  | tm_binder : binder Sort → Tm → Tm → Tm

  | tm_eq : Tm → Tm → Tm → Tm → Tm

  | tm_eq_refl : Tm → Tm
  | tm_eq_symm : Tm → Tm
  | tm_eq_tran : Tm → Tm → Tm
  | tm_eq_app  : Tm → Tm → Tm
  | tm_eq_binder : binder Sort → Tm → Tm → Tm
  | tm_eq_beta : Tm → Tm
  | tm_eq_iota : Tm → Tm
.

Declare Scope PTSO_scope.
Delimit Scope PTSO_scope with O.

Notation "` I"     := (tm_sort I)   (at level 1)  : PTSO_scope.
Notation "♭ N"     := (tm_bvar N)   (at level 1)  : PTSO_scope.
Notation "X ^^ A"  := (tm_fvar (annotated_unfinite A X)) (at level 10)  : PTSO_scope.
Notation "A ‼ B"   := (tm_cast A B) (at level 15, left  associativity) : PTSO_scope.
Notation "M ∙ N"   := (tm_app  M N) (at level 15, left  associativity) : PTSO_scope.
Notation "'λ' [ S , T ] A ,  B" := (tm_binder (@binder_lambda Sort S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'Π' [ S , T ] A ,  B" := (tm_binder (@binder_pi Sort S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "[ M : A ] ∼ [ N : B ]" := (tm_eq M A N B) (at level 20, M, A, N, B at level 30, no associativity) : PTSO_scope.

Notation "'ρ' I"   := (tm_eq_refl I)                  (at level 6)  : PTSO_scope.
Notation "'σ' N"   := (tm_eq_symm N)                  (at level 6)  : PTSO_scope.
Notation "M ． N"   := (tm_eq_tran M N)                (at level 25, left associativity)  : PTSO_scope.
Notation "'β' M"   := (tm_eq_beta M)                  (at level 6) : PTSO_scope.
Notation "'ι' M"   := (tm_eq_iota M)                  (at level 6) : PTSO_scope.
Notation "M ∙∼ N"  := (tm_eq_app M N)                 (at level 15, left  associativity) : PTSO_scope.
Notation "'λ∼' [ S , T ] A ,  B" := (tm_eq_binder (@binder_lambda Sorts S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'Π∼' [ S , T ] A ,  B" := (tm_eq_binder (@binder_pi Sorts S T)     A B) (at level 20, A at level 200, right associativity) : PTSO_scope.

Open Scope PTSO_scope.

(**************************************************************************************************)
(**************************************************************************************************)
(****************************************** SUBSTITUTION ******************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Notation free_var a  := (@Annotated V Tm a).
Notation fvar        := (@Annotated_box V Tm).
Notation mk_fvar v a := (annotated_box_unfinite a v).

Definition free_var_as_tm {a} (v : free_var a) := tm_fvar v.
Definition fvar_as_tm         (v : fvar)       := tm_fvar (annotated_unbox v).

Coercion fvar_as_tm : fvar >-> Tm.

Ltac destruct_fvar :=
  match goal with
  | [ H : fvar |- _ ] => let x := fresh "x" in
                         let P := fresh "H" in
                         destruct H as [z P]; destruct P
  | [ H : free_var ?E  |- _ ] => destruct H
  end.

Ltac open_solve := simpl in *; (simpl_eq || destruct_fvar); remove_trivial_eq; immediate.

(******************** Comparison ********************)

Fixpoint tm_equal (a b : Tm) : bool :=
  match a, b with
  | ` s1, ` s2     => s1 == s2
  | ♭ n , ♭ m      => n == m
  | x ^^ A, y ^^ B => (tm_equal A B) && (x == y)
  | M ∙ N, A ∙ B   => tm_equal M A && tm_equal N B
  | M ‼ H, N ‼ G   => tm_equal M N && tm_equal H G
  | tm_binder b M N, tm_binder b' A B => (b == b') && tm_equal M A && tm_equal N B
  | [ M : A ] ∼ [ N : B ], [ M' : A' ] ∼ [ N' : B' ] => tm_equal M M' && tm_equal A A' && tm_equal N N' && tm_equal B B'
  | ρ M, ρ N => tm_equal M N
  | σ H, σ G => tm_equal H G
  | β M, β N => tm_equal M N
  | ι M, ι N => tm_equal M N
  | H ． H', G ． G'       => tm_equal H G && tm_equal H' G'
  | H ∙∼ H', G ∙∼ G'       => tm_equal H G && tm_equal H' G'
  | tm_eq_binder b H H', tm_eq_binder b' G G' => (b == b') && tm_equal H G && tm_equal H' G'
  | _, _ => false
  end.

Lemma tm_eqP : forall x y, reflect (x = y) ( tm_equal x y).
  elim; intros; repeat destruct_fvar; destruct y; obvious; repeat destruct_fvar; apply/iffP.
  - apply/eqP. obvious. obvious.
  - apply/eqP. obvious. obvious.
  - apply/andP. move=> [] /X ? /eqP ?; by subst. move=> [] /X ? ? /eqP ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /andP [] /eqP ? /X ? /X0 ?; by subst. move=> [] /eqP ? /X ? /X0 ?. split; eauto. by apply/andP.
  - apply/andP. move=> [] /andP [] /andP [] /X ? /X0 ? /X1 ? /X2 ?; by subst. move=> [] /X ? /X0 ? /X1 ? /X2 ?; do 3 (split; eauto; apply/andP).
  - apply/X. obvious. obvious.
  - apply/X. obvious. obvious.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /andP [] /eqP ? /X ? /X0 ?; by subst. move=> [] /eqP ? /X ? /X0 ?. split; eauto. by apply/andP.
  - apply/X. obvious. obvious.
  - apply/X. obvious. obvious.
Qed.

HB.instance Definition _ := hasDecEq.Build Tm tm_eqP.

Fixpoint tm_size (M : Tm) : nat :=
  match M with
  | ` s    => 0
  | ♭ n    => 0
  | x ^^ A => (tm_size A).+1
  | M ∙ N  => (tm_size M + tm_size N).+1
  | M ‼ H  => (tm_size M + tm_size H).+1
  | tm_binder b M N => (tm_size M + tm_size N).+1
  | [ N : A ] ∼ [ M : B ] => (tm_size N + tm_size A + tm_size M + tm_size B).+1
  | ρ M    => (tm_size M).+1
  | σ H    => (tm_size H).+1
  | β M    => (tm_size M).+1
  | ι M    => (tm_size M).+1
  | H ． G => (tm_size H + tm_size G).+1
  | H ∙∼ G => (tm_size H + tm_size G).+1
  | tm_eq_binder b H G => (tm_size H + tm_size G).+1
  end.

Theorem well_founded_tm_size  : well_founded (ltof Tm   tm_size). exact: well_founded_ltof. Qed.

Corollary wf_tm_ind : ∀ P : Tm → Prop, (∀ x : Tm, (∀ y : Tm, ltof Tm tm_size y x → P y) → P x) → ∀ a : Tm, P a.
  exact: well_founded_ind well_founded_tm_size.
Qed.

(**************************************** ************ ****************************************)
(**************************************** OPEN / CLOSE ****************************************)
(**************************************** ************ ****************************************)

Local Hint Unfold open close : core.

Section OPEN.
  Context {A : Type}.
  Variable F : A → Tm.

  Fixpoint tm_open (i : nat) (v : A) (M : Tm) : Tm :=
    match M with
    | ` s    => ` s
    | ♭ n    => if n == i then F v else ♭ n
    | x ^^ A => x ^^ A
    | M ∙ N  => (tm_open i v M) ∙ (tm_open  i v N)
    | M ‼ H  => (tm_open i v M) ‼ (tm_open i v H)
    | tm_binder b M N => tm_binder b (tm_open i v M) (tm_open (S i) v N)
    | [ N : A ] ∼ [ M : B ] => [ (tm_open i v N) : (tm_open i v A) ] ∼ [ (tm_open i v M) : (tm_open i v B) ]
    | ρ M    => ρ (tm_open i v M)
    | σ H    => σ (tm_open i v H)
    | β M    => β (tm_open i v M)
    | ι M    => ι (tm_open i v M)
    | H ． G => (tm_open i v H) ． (tm_open i v G)
    | H ∙∼ G => (tm_open i v H) ∙∼ (tm_open i v G)
    | tm_eq_binder b H G => tm_eq_binder b (tm_open i v H) (tm_open (S i) v G)
    end.
End OPEN.

Notation tm_open_fvar := (tm_open fvar_as_tm).
Notation tm_open_tm   := (tm_open (fun x => x)).


Notation "M ⟨ k ↜≔ N ⟩" := (tm_open_tm k N M) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜≔ N ⟩" := (tm_open_tm 0 N M) (at level 10, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜≔= N ⟩" := (tm_open_tm k N M) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜≔= N ⟩" := (tm_open_tm 0 N M) (at level 10, left associativity) : PTSO_scope.


Section CLOSE.
  Context {A : Type}.
  Variable F : A → Tm.

  Fixpoint tm_close (i : nat) (v : A) (M : Tm) : Tm :=
    match M with
    | ` s    => ` s
    | ♭ n    => ♭ n
    | x ^^ A => if F v == (x ^^ A) then ♭ i else x ^^ A
    | M ∙ N  => (tm_close i v M) ∙ (tm_close  i v N)
    | M ‼ H  => (tm_close i v M) ‼ (tm_close i v H)
    | tm_binder b M N => tm_binder b (tm_close i v M) (tm_close (S i) v N)
    end
  with tm_close (i : nat) (v : A) (H : Tm) : Tm :=
    match H with
    | ρ M    => ρ (tm_close i v M)
    | σ H    => σ (tm_close i v H)
    | β M    => β (tm_close i v M)
    | ι M    => ι (tm_close i v M)
    | H ． G => (tm_close i v H) ． (tm_close i v G)
    | H ∙≡ G => (tm_close i v H) ∙≡ (tm_close i v G)
    | tm_binder b H G => tm_binder b (tm_close i v H) (tm_close (S i) v G)
    end.
End CLOSE.

Notation  tm_close_fvar :=  (tm_close fvar_as_tm).
Notation tm_close_fvar := (tm_close fvar_as_tm).

(******************** ***** ********************)
(******************** FACTS ********************)
(******************** ***** ********************)

Lemma tm_tm_open_fvar_idempotent :
  (∀ {X : Tm}  i a b, tm_open_fvar  i a (tm_open_fvar  i b X) = tm_open_fvar  i b X) ∧
  (∀ {X : Tm} i a b, tm_open_fvar i a (tm_open_fvar i b X) = tm_open_fvar i b X).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_tm_close_fvar_idempotent :
  (∀ {X : Tm}  i j a, tm_close_fvar  i a (tm_close_fvar  j a X) = tm_close_fvar  j a X) ∧
  (∀ {X : Tm} i j a, tm_close_fvar i a (tm_close_fvar j a X) = tm_close_fvar j a X).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_tm_open_fvar_close_fvar_is_close_fvar :
  (∀ {X : Tm}  i a, tm_close_fvar  i a (tm_open_fvar  i a X) = tm_close_fvar  i a X) ∧
  (∀ {X : Tm} i a, tm_close_fvar i a (tm_open_fvar i a X) = tm_close_fvar i a X).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_tm_close_fvar_open_is_open :
  (∀ {X : Tm} i a, tm_open_fvar i a (tm_close_fvar i a X) = tm_open_fvar i a X) ∧
  (∀ {X : Tm} i a, tm_open_fvar i a (tm_close_fvar i a X) = tm_open_fvar i a X).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_tm_open_fvar_comm :
  (∀ {X : Tm} i j a b, i ≠ j → tm_open_fvar i a (tm_open_fvar j b X) = tm_open_fvar j b (tm_open_fvar i a X)) ∧
  (∀ {X : Tm} i j a b, i ≠ j → tm_open_fvar i a (tm_open_fvar j b X) = tm_open_fvar j b (tm_open_fvar i a X)).
apply tm_tm_mut_ind=> //= *; repeat open_solve; crw; try crw; trivial; lia. Qed.


Lemma tm_tm_close_fvar_comm :
  (∀ {X : Tm} i j a b, a ≠ b → tm_close_fvar i a (tm_close_fvar j b X) = tm_close_fvar j b (tm_close_fvar i a X)) ∧
  (∀ {X : Tm} i j a b, a ≠ b → tm_close_fvar i a (tm_close_fvar j b X) = tm_close_fvar j b (tm_close_fvar i a X)).
apply tm_tm_mut_ind; obvious; repeat open_solve; try crw; try crw; by cnstr_injective_.
Qed.

Lemma tm_tm_close_fvar_open_comm :
  (∀ {X : Tm} i j a b, i ≠ j → a ≠ b → tm_open_fvar i a (tm_close_fvar j b X) = tm_close_fvar j b (tm_open_fvar i a X)) ∧
  (∀ {X : Tm} i j a b, i ≠ j → a ≠ b → tm_open_fvar i a (tm_close_fvar j b X) = tm_close_fvar j b (tm_open_fvar i a X)).
apply tm_tm_mut_ind; obvious; repeat open_solve; try crw; try crw; by cnstr_injective_ + immediate.
Qed.

Lemma tm_tm_open_fvar_double_perm :
  (∀ {X : Tm} i j a b, tm_open_fvar i b (tm_close_fvar i a (tm_open_fvar j b X)) = tm_open_fvar j b (tm_close_fvar j a (tm_open_fvar i a X))) ∧
  (∀ {X : Tm} i j a b, tm_open_fvar i b (tm_close_fvar i a (tm_open_fvar j b X)) = tm_open_fvar j b (tm_close_fvar j a (tm_open_fvar i a X))).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.


Lemma tm_tm_close_fvar_double_perm :
  (∀ {X : Tm} i j a b, tm_close_fvar j a (tm_open_fvar i a (tm_close_fvar j b X)) = tm_close_fvar j b (tm_open_fvar i b (tm_close_fvar i a X))) ∧
  (∀ {X : Tm} i j a b, tm_close_fvar j a (tm_open_fvar i a (tm_close_fvar j b X)) = tm_close_fvar j b (tm_open_fvar i b (tm_close_fvar i a X))).
apply tm_tm_mut_ind; obvious; repeat open_solve. Qed.

HB.instance Definition _ :=
  (isOC.Build fvar Tm
         (proj1 tm_tm_open_fvar_idempotent)
         (proj1 tm_tm_close_fvar_idempotent)
         (proj1 tm_tm_open_fvar_close_fvar_is_close_fvar)
         (proj1 tm_tm_close_fvar_open_is_open)
         (proj1 tm_tm_open_fvar_comm)
         (proj1 tm_tm_close_fvar_comm)
         (proj1 tm_tm_close_fvar_open_comm)
         (proj1 tm_tm_open_fvar_double_perm)
         (proj1 tm_tm_close_fvar_double_perm)).

HB.instance Definition _ :=
  (isOC.Build fvar Tm
         (proj2 tm_tm_open_fvar_idempotent)
         (proj2 tm_tm_close_fvar_idempotent)
         (proj2 tm_tm_open_fvar_close_fvar_is_close_fvar)
         (proj2 tm_tm_close_fvar_open_is_open)
         (proj2 tm_tm_open_fvar_comm)
         (proj2 tm_tm_close_fvar_comm)
         (proj2 tm_tm_close_fvar_open_comm)
         (proj2 tm_tm_open_fvar_double_perm)
         (proj2 tm_tm_close_fvar_double_perm)).

Lemma tm_tm_open_inj : (∀ (X Y : Tm)  n x, x ♯ X → x ♯ Y → X ⟨ n ↜ x ⟩ = Y ⟨ n ↜ x ⟩ → X = Y) ∧
                        (∀ (X Y : Tm) n x, x ♯ X → x ♯ Y → X ⟨ n ↜ x ⟩ = Y ⟨ n ↜ x ⟩ → X = Y).
   split; intros; eapply freshness_open_injective; eauto.
Qed.

(**************************************** ********* ****************************************)
(**************************************** FREE VARS ****************************************)
(**************************************** ********* ****************************************)

Section FV.
  Variable (g : fvar → fin fvar → fin fvar).

  Fixpoint tm_fv_ (f : fvar → fin fvar → fin fvar) (M : Tm) : fin fvar :=
    match M with
    | ` s    => {}
    | ♭ n    => {}
    | tm_fvar A a => f (annotated_box a) (tm_fv_ g A)
    | M ∙ N  => (tm_fv_ f M) ∪ (tm_fv_ f  N)
    | M ‼ H  => (tm_fv_ f M) ∪ (tm_fv_ f H)
    | tm_binder b M N => (tm_fv_ f M) ∪ (tm_fv_ f N)
    end
  with tm_fv_ (f : fvar → fin fvar → fin fvar) (H : Tm) : fin fvar :=
    match H with
    | ρ M    => tm_fv_ f M
    | σ H    => tm_fv_ f H
    | β M    => tm_fv_ f M
    | ι M    => tm_fv_ f M
    | H ． G => (tm_fv_ f H) ∪ (tm_fv_ f G)
    | H ∙≡ G => (tm_fv_ f H) ∪ (tm_fv_ f G)
    | tm_binder b H G => (tm_fv_ f H) ∪ (tm_fv_ f G)
    end.
End FV.

Notation     tm_fv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x _ => {{ x }}    ) M).
Notation    tm_hfv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x y => {{ x }} ∪ y) M).
Notation   tm_hafv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun _ y =>           y) M).

Notation     tm_fv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x _ => {{ x }}    ) M).
Notation    tm_hfv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x y => {{ x }} ∪ y) M).
Notation   tm_hafv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun _ y =>           y) M).

Lemma tm_tm_fv_sub_hfv : (∀ (x : Tm),   tm_fv x ⊆  tm_hfv x) ∧
                          (∀ (x : Tm), tm_fv x ⊆ tm_hfv x).
  autounfold; apply tm_tm_mut_ind=> *; obvious using @fin_in.
Qed.

Lemma tm_tm_hafv_sub_hfv : (∀ (x : Tm),   tm_hafv x ⊆  tm_hfv x) ∧
                            (∀ (x : Tm), tm_hafv x ⊆ tm_hfv x).
  autounfold; apply tm_tm_mut_ind=> *; obvious using @fin_in.
Qed.

Lemma tm_tm_fv_hfv_sub_fv_hafv : (∀ (x : Tm),   tm_hfv x ⊆ ( tm_fv x ∪  tm_hafv x)) ∧
                                  (∀ (x : Tm), tm_hfv x ⊆ (tm_fv x ∪ tm_hafv x)).
  autounfold; apply tm_tm_mut_ind=> /= *; inst; simplify using @fin_in; eauto; inst; simplify using @fin_in; eauto.
Qed.

Lemma tm_tm_fv_hafv_equiv_hfv : (∀ (x : Tm),  ( tm_fv x ∪  tm_hafv x) ⇔  tm_hfv x) ∧
                                 (∀ (x : Tm), (tm_fv x ∪ tm_hafv x) ⇔ tm_hfv x).
  intuition; try apply tm_tm_fv_hfv_sub_fv_hafv; move=> ? ?; simplify using @fin_in; by [ apply tm_tm_fv_sub_hfv | apply tm_tm_hafv_sub_hfv ].
Qed.

Lemma annotation_smaller : (∀ B A x, (mk_fvar x A) ∈  tm_hfv B → tm_size A <  tm_size B) ∧
                           (∀ B A x, (mk_fvar x A) ∈ tm_hfv B → tm_size A < tm_size B).
  apply tm_tm_mut_ind=> /= t IH A x *; inst; try lia; simplify using @fin_in; inst; try lia; simplify using @fin_in; open_solve.
Qed.

Lemma annotation_noncyclic_hfv : ∀ A x, (mk_fvar x A) ∉ tm_hfv A.
  move=> A x ?. apply/negP /negbT /ltnn. apply/negPn. eapply annotation_smaller; eauto.
Qed.

Lemma annotation_noncyclic_fv : ∀ A x, (mk_fvar x A) ∉ tm_fv A.
  by move=> A x /(fst tm_tm_fv_sub_hfv) /annotation_noncyclic_hfv.
Qed.

Lemma annotation_noncyclic_hafv : ∀ A x, (mk_fvar x A) ∉ tm_hafv A.
  by move=> A x /(fst tm_tm_hafv_sub_hfv) /annotation_noncyclic_hfv.
Qed.

Local Hint Resolve annotation_noncyclic_hfv annotation_noncyclic_fv annotation_noncyclic_hafv : core.

Ltac gather_fvars :=
  let A := gather_fin_with (fun x : fin fvar => x) in
  let B := gather_fin_with (fun x : Tm  => tm_fv x) in
  let C := gather_fin_with (fun x : Tm => tm_fv x) in
  let D := gather_fin_with (fun x : Tm  => tm_hafv x) in
  let E := gather_fin_with (fun x : Tm => tm_hafv x) in
  (* Only need fv and hafv by tm_tm_fv_hafv_equiv_hfv.
     We could include hfv, but that dirties the context.
     We prefer fv + hafv over hfv so we don't need to apply any lemma to split. *)
  constr:(A ∪ B ∪ C ∪ D ∪ E).

Ltac generate_fvar x A :=
  let Z := gather_fvars in
  let P := fresh "P" in
  move: (choose_annotated_unfinite A Z) => [x P];
  repeat split_not_in_union.

Notation  tm_is_fresh a X := (~~ (a ∈?  tm_fv X)).
Notation tm_is_fresh a X := (~~ (a ∈? tm_fv X)).

Notation  tm_is_hfresh a X := (~~ (a ∈?  tm_hfv X)).
Notation tm_is_hfresh a X := (~~ (a ∈? tm_hfv X)).

Notation  tm_is_hafresh a X := (~~ (a ∈?  tm_hafv X)).
Notation tm_is_hafresh a X := (~~ (a ∈? tm_hafv X)).

(******************** ***** ********************)
(******************** FACTS ********************)
(******************** ***** ********************)

Lemma tm_tm_hafv_ignores_open : (∀ M x, x ∉  tm_hafv M → ∀ n, x ∉  tm_hafv (M ⟨ n ↜ x ⟩)) ∧
                                 (∀ M x, x ∉ tm_hafv M → ∀ n, x ∉ tm_hafv (M ⟨ n ↜ x ⟩)).
  autounfold; apply tm_tm_mut_ind => //= *; repeat open_solve; first (eapply annotation_noncyclic_hfv; eauto); simplify using @fin_in; eauto.
Qed.

Lemma tm_tm_open_ignores_hafv : (∀ M x n, x ∉  tm_hafv (M ⟨ n ↜ x ⟩) → x ∉  tm_hafv M) ∧
                                 (∀ M x n, x ∉ tm_hafv (M ⟨ n ↜ x ⟩) → x ∉ tm_hafv M).
  autounfold; apply tm_tm_mut_ind => //= *; repeat open_solve; first (eapply annotation_noncyclic_hfv; eauto); simplify using @fin_in; eauto.
  Unshelve. all: eauto.
Qed.

Lemma freshness_implies_is_fresh  : (∀ (x : Tm)  a, ∀ n, x ⟨ n ↝ a ⟩ = x → (tm_is_fresh a x)) ∧
                                    (∀ (x : Tm) a, ∀ n, x ⟨ n ↝ a ⟩ = x → (tm_is_fresh a x)).
  autounfold. simpl in *; apply tm_tm_mut_ind=> //= *;
  first (repeat open_solve; apply /eqP => ?); simplify; eauto; apply/orP => * []; apply/negP; eauto.
Qed.

Lemma is_fresh_implies_freshness  : (∀ (x : Tm)  a n, (tm_is_fresh a x)  → x ⟨ n ↝ a ⟩ = x) ∧
                                    (∀ (x : Tm) a n, (tm_is_fresh a x) → x ⟨ n ↝ a ⟩ = x).
  autounfold.
  apply tm_tm_mut_ind; obvious; revert_top;
  first [ move/eqP; repeat destruct_fvar; rewrite /fvar_as_tm //; case_eqp
        | move/orP ]; obvious; f_equal; obvious.
Qed.

Lemma freshness_iff_is_fresh  : (∀ (x : Tm)  a, (a ♯ x) ↔ (tm_is_fresh a x)) ∧
                                (∀ (x : Tm) a, (a ♯ x) ↔ (tm_is_fresh a x)).
  intuition; first [ eapply freshness_implies_is_fresh | eapply is_fresh_implies_freshness ]; eauto.
Qed.

Lemma tm_tm_freshnessP : (∀ (x : Tm)  a, reflect (a ♯ x) (tm_is_fresh  a x)) *
                          (∀ (x : Tm) a, reflect (a ♯ x) (tm_is_fresh a x)).
  split=> *; apply Bool.iff_reflect; apply freshness_iff_is_fresh.
Qed.

Definition  tm_freshnessP := fst tm_tm_freshnessP.
Definition tm_freshnessP := snd tm_tm_freshnessP.

Lemma tm_tm_in_fv_implies_freshness : (∀ (x : Tm)  {V} (f : V → fvar), supports f (tm_fv x) x) ∧
                                       (∀ (x : Tm) {V} (f : V → fvar), supports f (tm_fv x) x).
  rewrite/supports. apply tm_tm_mut_ind => *; first [ apply/tm_freshnessP | apply/tm_freshnessP ]; by apply/fin_inP.
Qed.

Lemma tm_tm_freshness_implies_in_fv : (∀ (x : Tm)  {V} f (a : V), (f a ♯ x) → (f a) ∉ (tm_fv  x)) ∧
                                 (∀ (x : Tm) {V} f (a : V), (f a ♯ x) → (f a) ∉ (tm_fv x)).
  apply tm_tm_mut_ind=> *; apply/fin_inP; first [ apply/tm_freshnessP | apply/tm_freshnessP ]; eauto; unfold freshness in *; by simplify.
Qed.

(**************************************** ********** ****************************************)
(**************************************** CLOSEDNESS ****************************************)
(**************************************** ********** ****************************************)

Fixpoint tm_mi (M : Tm) : nat :=
  match M with
  | ` s    => 0
  | ♭ n    => n.+1
  | x ^^ A => 0
  | M ∙ N  => maxn (tm_mi M) (tm_mi  N)
  | M ‼ H  => maxn (tm_mi M) (tm_mi H)
  | tm_binder b M N => maxn (tm_mi M) (tm_mi N).-1
 end
with tm_mi (H : Tm) : nat :=
  match H with
  | ρ M    => tm_mi M
  | σ H    => tm_mi H
  | β M    => tm_mi M
  | ι M    => tm_mi M
  | H ． G => maxn (tm_mi H) (tm_mi G)
  | H ∙≡ G => maxn (tm_mi H) (tm_mi G)
  | tm_binder b H G => maxn (tm_mi H) (tm_mi G).-1
  end.


Notation  tm_is_locally_closed n X := (tm_mi  X <= n).
Notation tm_is_locally_closed n X := (tm_mi X <= n).

Fixpoint tm_lc (m : nat) (M : Tm) : Prop :=
  match M with
  | ` s    => true
  | ♭ n    => n < m
  | x ^^ A => true
  | M ∙ N  => (tm_lc m M) ∧ (tm_lc m N)
  | M ‼ H  => (tm_lc m M) ∧ (tm_lc m H)
  | tm_binder b M N => (tm_lc m M) ∧ (tm_lc (S m) N)
 end
with tm_lc (m : nat) (H : Tm) : Prop :=
  match H with
  | ρ M    => tm_lc m M
  | σ H    => tm_lc m H
  | β M    => tm_lc m M
  | ι M    => tm_lc m M
  | H ． G => (tm_lc m H) ∧ (tm_lc m G)
  | H ∙≡ G => (tm_lc m H) ∧ (tm_lc m G)
  | tm_binder b H G => (tm_lc m H) ∧ (tm_lc (S m) G)
  end.

(******************** ***** ********************)
(******************** FACTS ********************)
(******************** ***** ********************)

Lemma local_closedness_implies_lc :  (∀ (x : Tm)  (i : nat), (i ≻ x) → (tm_lc  i x)) ∧
                                     (∀ (x : Tm) (i : nat), (i ≻ x) → (tm_lc i x)).
  autounfold. apply tm_tm_mut_ind => /=; intros; try split;
    first [ (apply/(@contra_ltn 0 i.+1) => *; eauto; inst; simpl_eq; simplify; immediate)
          | by destruct_fvar
          | use_hypothesis; move=> j ?; try (given* (0 < j) by lia; given* (i <= j.-1) by lia; bind* j.-1);
            inst; repeat simplify; obvious ];
  do 2 revert_top; rewrite prednK; eauto.
Qed.

Lemma lc_implies_local_closedness :  (∀ (x : Tm)  (i : nat), (tm_lc  i x) → (i ≻ x)) ∧
                                     (∀ (x : Tm) (i : nat), (tm_lc i x) → (i ≻ x)).
  autounfold. apply tm_tm_mut_ind; obvious; exists (choose_annotated_box (♭ 0) {});
  given* (i.+1 <= j.+1) by lia; bind* (i.+1); bind* (j.+1) => //=;
  by first [ case_eqp; immediate; lia  | destruct_fvar | inst; repeat simplify; move=> *; f_equal; eapply idempotent_open_renaming; eauto ].
Qed.

Lemma local_closedness_iff_lc :  (∀ (x : Tm)  (i : nat), (tm_lc  i x) ↔ (i ≻ x)) ∧
                                 (∀ (x : Tm) (i : nat), (tm_lc i x) ↔ (i ≻ x)).
  intuition; by first [ apply local_closedness_implies_lc | apply lc_implies_local_closedness ].
Qed.

Lemma lc_implies_is_locally_closed : (∀ (x : Tm)  (i : nat), (tm_lc  i x) → (tm_is_locally_closed  i x)) ∧
                                  (∀ (x : Tm) (i : nat), (tm_lc i x) → (tm_is_locally_closed i x)).
  apply tm_tm_mut_ind; simpl; intros; trivial; solve [ destruct_fvar; eauto | bind (i.+1) => *; try simplify; inst; lia ].
Qed.

Lemma is_locally_closed_implies_lc : (∀ (x : Tm)  (i : nat), (tm_is_locally_closed  i x) → (tm_lc  i x)) ∧
                                     (∀ (x : Tm) (i : nat), (tm_is_locally_closed i x) → (tm_lc i x)).
  apply tm_tm_mut_ind; trivial; obvious; by first [ destruct_fvar | use_hypothesis; lia ].
Qed.

Lemma lc_iff_is_locally_closed : (∀ (x : Tm)  (i : nat), (tm_lc  i x) ↔ (tm_is_locally_closed  i x)) ∧
                                 (∀ (x : Tm) (i : nat), (tm_lc i x) ↔ (tm_is_locally_closed i x)).
  intuition; by [ apply lc_implies_is_locally_closed | apply is_locally_closed_implies_lc ].
Qed.

Lemma tm_tm_local_closednessP : (∀ (x : Tm)  (i : nat), reflect (i ≻ x) (tm_is_locally_closed  i x)) *
                                 (∀ (x : Tm) (i : nat), reflect (i ≻ x) (tm_is_locally_closed i x)).
  split=> *; apply/equivP; first [ apply Bool.iff_reflect | apply local_closedness_iff_lc ]; apply lc_iff_is_locally_closed.
Qed.

Definition  tm_local_closednessP := fst tm_tm_local_closednessP.
Definition tm_local_closednessP := snd tm_tm_local_closednessP.


Lemma tm_tm_local_closedness_from_mi : (∀ (x : Tm),  tm_mi  x ≻ x) ∧
                                        (∀ (x : Tm), tm_mi x ≻ x).
  apply tm_tm_mut_ind=> *; (apply/tm_local_closednessP || apply/tm_local_closednessP); lia.
Qed.

Lemma tm_tm_local_closedness_existsT : (∀ (x : Tm),  { i : nat | i ≻ x }) *
                                       (∀ (x : Tm), { i : nat | i ≻ x }).
  split=> x; [ exists (tm_mi x) | exists (tm_mi x) ]; apply tm_tm_local_closedness_from_mi.
Qed.

Lemma tm_tm_local_closedness_exists : (∀ (x : Tm),  ∃ i : nat, i ≻ x ) ∧
                                       (∀ (x : Tm), ∃ i : nat, i ≻ x ).
  split=> x; [ exists (tm_mi x) | exists (tm_mi x) ]; apply tm_tm_local_closedness_from_mi.
Qed.


Lemma lc_incremented_by_open (a : fvar) :
    (∀ (x : Tm)  i,  tm_lc i (x ⟨ i ↜ a ⟩) →  tm_lc i.+1 x) ∧
    (∀ (x : Tm) i, tm_lc i (x ⟨ i ↜ a ⟩) → tm_lc i.+1 x).
  autounfold. apply tm_tm_mut_ind=> //= *; obvious; repeat open_solve.
Qed.

Lemma local_closedness_incremented_by_open i (a : fvar) :
    (∀ (x : Tm),  i ≻ x ⟨ i ↜ a ⟩ → i.+1 ≻ x) ∧
    (∀ (x : Tm), i ≻ x ⟨ i ↜ a ⟩ → i.+1 ≻ x).
  split; move=> ?; [ move/(fst local_closedness_implies_lc) | move/(snd local_closedness_implies_lc) ];
  move=> *; apply lc_implies_local_closedness; eapply lc_incremented_by_open; eauto.
Qed.

HB.instance Definition _ :=
  (isLN.Build fvar Tm
      (fun x y => tm_is_locally_closed x y)
      (fst tm_tm_local_closednessP)
      (fun x y => tm_is_fresh x y)
      (fst tm_tm_freshnessP)
      (fun M => tm_fv M)
      (proj1 tm_tm_in_fv_implies_freshness)
      (fst tm_tm_local_closedness_existsT)).

HB.instance Definition _ :=
  (isLN.Build fvar Tm
      (fun x y => tm_is_locally_closed x y)
      (snd tm_tm_local_closednessP)
      (fun x y => tm_is_fresh x y)
      (snd tm_tm_freshnessP)
      (fun M => tm_fv M)
      (proj2 tm_tm_in_fv_implies_freshness)
      (snd tm_tm_local_closedness_existsT)).


(**************************************** ************ ****************************************)
(**************************************** SUBSTITUTION ****************************************)
(**************************************** ************ ****************************************)

Section SUBST.
  Variable (f : V → Tm → Tm → Tm).

Fixpoint tm_subst_ (M : Tm) (v : fvar) (X : Tm) {struct M} : Tm :=
  match M with
  | ` s    => ` s
  | ♭ n    => ♭ n
  | x ^^ A =>
      if (mk_fvar x A) == v
      then X
      else f x A (tm_subst_ A v X)
  | M ∙ N  => (tm_subst_ M v X) ∙ (tm_subst_ N v X)
  | M ‼ H  => (tm_subst_ M v X) ‼ (tm_subst_ H v X)
  | tm_binder b M N => tm_binder b (tm_subst_ M v X) (tm_subst_ N v X)
 end
with tm_subst_ (H : Tm) (v : fvar) (X : Tm) : Tm :=
  match H with
  | ρ M    => ρ (tm_subst_ M v X)
  | σ H    => σ (tm_subst_ H v X)
  | β M    => β (tm_subst_ M v X)
  | ι M    => ι (tm_subst_ M v X)
  | H ． G => (tm_subst_ H v X) ． (tm_subst_ G v X)
  | H ∙≡ G => (tm_subst_ H v X) ∙≡ (tm_subst_ G v X)
  | tm_binder b H G => tm_binder b (tm_subst_ H v X) (tm_subst_ G v X)
  end.
End SUBST.

Notation  tm_subst M x X := (tm_subst_  (fun y A _ => y ^^ A) M x X).
Notation tm_subst M x X := (tm_subst_ (fun y A _ => y ^^ A) M x X).

Notation  tm_hsubst M x X := (tm_subst_  (fun y _ A => y ^^ A) M x X).
Notation tm_hsubst M x X := (tm_subst_ (fun y _ A => y ^^ A) M x X).

Notation "M [   x ≔  X ]" := ( tm_subst M x X) (at level 5, left associativity) : PTSO_scope.
Notation "M [   x ≔= X ]" := (tm_subst M x X) (at level 5, left associativity) : PTSO_scope.

Notation "M [h| x ≔  X ]" := ( tm_hsubst M x X) (at level 5, left associativity) : PTSO_scope.
Notation "M [h| x ≔= X ]" := (tm_hsubst M x X) (at level 5, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜ x ≔ N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜ x ≔ N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜ x ≔= N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜ x ≔= N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSO_scope.

Lemma is_fresh_implies_idempotent_subst : (∀ M x, x ∉ tm_fv M  → ∀ N, M [ x ≔ N ] = M) ∧
                                          (∀ M x, x ∉ tm_fv M → ∀ N, M [ x ≔= N ] = M).
  autounfold. apply tm_tm_mut_ind=> //= *; obvious; first repeat open_solve; crush.
Qed.

Lemma not_hfv_implies_idempotent_hsubst : (∀ M x, x ∉  tm_hfv M → ∀ N, M [h| x ≔  N ] = M) ∧
                                          (∀ M x, x ∉ tm_hfv M → ∀ N, M [h| x ≔= N ] = M).
  autounfold. apply tm_tm_mut_ind=> //= *; first repeat open_solve; crush.
Qed.

Lemma freshness_implies_idempotent_subst : (∀ M x, x ♯ M → ∀ N, M [ x ≔ N ]  = M) ∧
                                           (∀ M x, x ♯ M → ∀ N, M [ x ≔= N ] = M).
  split; move=> M x. by move/tm_freshnessP /fin_inP /(fst is_fresh_implies_idempotent_subst).
                     by move/tm_freshnessP /fin_inP /(snd is_fresh_implies_idempotent_subst).
Qed.

Lemma substitution : (∀ M N L x y, x ♯ L → x ≠ y → M [ x ≔  N ] [ y ≔  L ] = M [ y ≔  L ] [ x ≔  N [ y ≔ L ] ]) ∧
                     (∀ M N L x y, x ♯ L → x ≠ y → M [ x ≔= N ] [ y ≔= L ] = M [ y ≔= L ] [ x ≔= N [ y ≔ L ] ]) .
  apply tm_tm_mut_ind=> //= *; by [ repeat open_solve; rewrite (fst freshness_implies_idempotent_subst) | f_equal; eauto ].
Qed.


Lemma tm_tm_open_tm_is_open_subst : (∀ M N x k, x ♯ M → M ⟨ k ↜≔  N ⟩ = M ⟨ k ↜ x ≔  N ⟩) ∧
                                     (∀ M N x k, x ♯ M → M ⟨ k ↜≔= N ⟩ = M ⟨ k ↜ x ≔= N ⟩).
  autounfold. apply tm_tm_mut_ind=> //= *; first repeat open_solve; first (repeat open_solve; obvious); crw; try crw; obvious; eapply idempotent_close_any; eauto.
Qed.

Lemma tm_tm_local_closedness_open_tm : (∀ M n, n ≻ M → ∀ N, M ⟨ n ↜≔ N  ⟩ = M) ∧
                                        (∀ M n, n ≻ M → ∀ N, M ⟨ n ↜≔= N ⟩ = M).
  split; intros; generate_fvar x N.
  - unshelve erewrite (fst tm_tm_open_tm_is_open_subst). exact (mk_fvar x N).
    rewrite (fst freshness_implies_idempotent_subst); rewrite (local_closedness_idempotent_open _ H); eauto.
    apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.

  - unshelve erewrite (snd tm_tm_open_tm_is_open_subst). exact (mk_fvar x N).
    rewrite (snd freshness_implies_idempotent_subst); rewrite (local_closedness_idempotent_open _ H); eauto.
    apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.
Qed.


Lemma tm_tm_hsubst_as_subst : (∀ M x, x ∉  tm_hafv M → ∀ N, M [h| x ≔  N ] = M [ x ≔  N ]) ∧
                               (∀ M x, x ∉ tm_hafv M → ∀ N, M [h| x ≔= N ] = M [ x ≔= N ]).
  apply tm_tm_mut_ind; obvious; first (repeat open_solve; by rewrite (fst not_hfv_implies_idempotent_hsubst)); f_equal; eauto.
Qed.

Lemma tm_tm_open_hsubst_is_hsubst_open : (∀ M : Tm,  ∀ A B N n x y, n ≻ N → x ≠ y →  M ⟨ n ↜ mk_fvar x A ⟩ [h| mk_fvar y B ≔  N] = M [h| mk_fvar y B ≔  N] ⟨ n ↜ mk_fvar x (A [h| mk_fvar y B ≔ N]) ⟩) ∧
                                          (∀ M : Tm, ∀ A B N n x y, n ≻ N → x ≠ y →  M ⟨ n ↜ mk_fvar x A ⟩ [h| mk_fvar y B ≔= N] = M [h| mk_fvar y B ≔= N] ⟨ n ↜ mk_fvar x (A [h| mk_fvar y B ≔ N]) ⟩).
  autounfold. apply tm_tm_mut_ind => //=; intros; [ repeat open_solve; obvious | repeat open_solve; obvious | .. ];
  first (symmetry; eapply local_closedness_idempotent_open; eauto);
  crw; eauto; try crw; eauto; given (n <= n.+1) => *; eapply local_closedness_weaken; eauto.
  Unshelve. all: eapply choose_annotated_box; eauto.
Qed.

Lemma tm_tm_open_tm_hsubst_is_hsubst_open_tm : (∀ M : Tm,  ∀ N L n x, n ≻ L → M ⟨ n ↜≔  N ⟩ [h| x ≔  L ] =  M [h| x ≔  L ] ⟨ n ↜≔  N [h| x ≔ L ] ⟩ ) ∧
                                                (∀ M : Tm, ∀ N L n x, n ≻ L → M ⟨ n ↜≔= N ⟩ [h| x ≔= L ] =  M [h| x ≔= L ] ⟨ n ↜≔= N [h| x ≔ L ] ⟩ ).
  apply tm_tm_mut_ind; crush; repeat open_solve; symmetry; by eapply tm_tm_local_closedness_open_tm.
Qed.

Lemma tm_tm_open_tm_cast_inj : (∀ X Y H n x A, mk_fvar x A ♯ X → mk_fvar x A ♯ Y → X ⟨ n ↜≔  (x ^^ A) ‼ H ⟩ = Y ⟨ n ↜≔  (x ^^ A) ‼ H ⟩ → X = Y) ∧
                                (∀ X Y H n x A, mk_fvar x A ♯ X → mk_fvar x A ♯ Y → X ⟨ n ↜≔= (x ^^ A) ‼ H ⟩ = Y ⟨ n ↜≔= (x ^^ A) ‼ H ⟩ → X = Y).
  have H1: ∀ Y x A y B n H, y ^^ B = Y ⟨ n ↜≔ x ^^ A ‼ H ⟩ → y ^^ B = Y.
  elim; obvious; open_solve.

  apply tm_tm_mut_ind; induction Y=> //=; intros; repeat open_solve; immediate; simplify; inst; subst; immediate; repeat open_solve;
                                      first ((do 3 revert_top)=> /esym /H1 <-; open_solve);
                                      bind* (idempotent_close_any 0 H4);
                                      bind* (idempotent_close_any 0 H8);
                                      bind n.+1 as Z;
                                      inst; by subst.
Qed.

Lemma tm_tm_subst_fvar_is_close_open : (∀ M x (y : fvar) n, n ≻ M → M [ x ≔  y ] = M ⟨ n ↝ x ⟩ ⟨ n ↜ y ⟩) ∧
                                        (∀ M x (y : fvar) n, n ≻ M → M [ x ≔= y ] = M ⟨ n ↝ x ⟩ ⟨ n ↜ y ⟩).
  autounfold; apply tm_tm_mut_ind=> //=; intros.
  - open_solve. given* (n0 <= n0) by lia. inst. simplify. simpl_eq. immediate.
  - destruct a0. case_eqp on  (mk_fvar s a) x. rewrite eq_refl. simpl. rewrite eq_refl. done.
                                               erewrite ifN_eqC; eauto. apply/eqP. destruct x.
                                               by case.
  - crush.
  - crush.
  - crw. crw. done. intros. inst. simplify. simplify. eauto. intros. bind j.-1 as j'. given (n <= j') by lia. move/(H1 j')=> [[? ? []]]. subst. rewrite prednK; try lia. eauto.
  - crush.
  - crush.
  - crush.
  - crush.
  - crw. crw. done. intros. inst. simplify. simplify. eauto. intros. bind j.-1 as j'. given (n <= j') by lia. move/(H1 j')=> [[? ? []]]. subst. rewrite prednK; try lia. eauto.
  - crush.
  - crush.
Qed.

Lemma tm_tm_rename_is_subst_fvar : (∀ M (x y : fvar), M [ x ≔  y ] = M ⟨ x ↦ y ⟩) ∧
                                    (∀ M (x y : fvar), M [ x ≔= y ] = M ⟨ x ↦ y ⟩).
  split=> M; bind (local_closedness_exists M)=> [[i p] ?] *; erewrite rename_unfold; try eapply tm_tm_subst_fvar_is_close_open; eauto.
Qed.

(**************************************************************************************************)
(**************************************************************************************************)
(**************************************** DERIVATION RULES ****************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Notation "'ℵ_' x : A , P" := ({ ℵ₁ : fin fvar & ∀ (y : V), (annotated_box_unfinite A y) ∉ ℵ₁ → (fun x => P) (annotated_box_unfinite A y) }) (at level 200, x name, A at level 200, right associativity) : PTSO_scope.
Reserved Notation "⊢ t : T"     (at level 80, t, T at level 30, no associativity).
Reserved Notation "⊢ H : M ≡ N" (at level 80, H, M, N at level 30, no associativity).

(******************** *** ********************)
(******************** RAW ********************)
(******************** *** ********************)


Inductive deriv_tm : Tm → Tm → Type :=
  | deriv_tm_sort_ {s1 s2} : Ax s1 s2 → ⊢ ` s1 : ` s2
  | deriv_tm_fvar_ {x A s} : ⊢ A : ` s → ⊢ x ^^ A : A
  | deriv_tm_pi_   {A B s1 s2} : Rl s1 s2 → ⊢ A : ` s1
                              → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ B ⟨ ↜ mk_fvar x A ⟩ : ` s2)
                              → ⊢ Π [ s1 , s2 ] A, B : ` s2
  | deriv_tm_lam_  {A B s1 s2 M}  : ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ M ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩)
                             → ⊢ Π [ s1 , s2 ] A, B : ` s2
                             → ⊢ λ [ s1 , s2 ] A, M : Π [ s1 , s2 ] A, B
  | deriv_tm_app_ {A B s1 s2 M N} : ⊢ M : Π [ s1 , s2 ] A, B → ⊢ N : A → ⊢ M ∙ N : B ⟨ ↜≔ N ⟩
  | deriv_tm_cast_ {A B M H s} : ⊢ M : A → ⊢ B : ` s → ⊢ H : A ≡ B → ⊢ M ‼ H : B

where "⊢ M : A" := (deriv_tm M A) : PTSO_scope

with deriv_tm : Tm → Tm → Tm → Type :=
  | deriv_tm_refl_ {A B} : ⊢ A : B →  ⊢ ρ A : A ≡ A
  | deriv_tm_symm_ {H A B} : ⊢ H : A ≡ B → ⊢ σ H : B ≡ A
  | deriv_tm_tran_ {H G A B C} : ⊢ H : A ≡ B → ⊢ G : B ≡ C → ⊢ H ．G : A ≡ C
  | deriv_tm_beta_ {M N s1 s2 A B} : ⊢ (λ [ s1 , s2 ] A, M) ∙ N : B → ⊢ β ((λ [ s1 , s2 ] A, M) ∙ N) : ((λ [ s1 , s2 ] A, M) ∙ N) ≡ M ⟨ ↜≔ N ⟩
  | deriv_tm_iota_ {M A B s H} : ⊢ M : A → ⊢ B : ` s → ⊢ H : A ≡ B → ⊢ ι (M ‼ H) : M ≡ M ‼ H
  | deriv_tm_pi_ {A A' B B' s s' H G} : ⊢ Π [ s , s' ] A, B : ` s → ⊢ Π [ s , s' ] A', B' : ` s'
                                       → ⊢ H : A ≡ A' → ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩ ≡ B' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                       → ⊢ (Π≡ [ s , s' ] H, G) : (Π [ s , s' ] A , B) ≡ (Π [ s , s' ] A' , B')
  | deriv_tm_lam_ {A A' M M' s s' B B' H G} : ⊢ λ [ s , s' ] A, M : B → ⊢ λ [ s , s' ] A', M' : B'
                                      → ⊢ H : A ≡ A' →  ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : M ⟨ ↜ mk_fvar x A ⟩ ≡ M' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                      → ⊢ (λ≡ [ s , s' ] H, G) : (λ [ s , s' ] A , M) ≡ (λ [ s , s' ] A' , M')
   | deriv_tm_app_ {M M' N N' B B' H G} : ⊢ M ∙ N : B → ⊢ M' ∙ N' : B'
                                        → ⊢ H : M ≡ M' → ⊢ G : N ≡ N'
                                        → ⊢ H ∙≡ G : (M ∙ N) ≡ (M' ∙ N')
where "⊢ H : M ≡ N" := (deriv_tm H M N) : PTSO_scope.

(**************************************** ***** ****************************************)
(**************************************** RULES ****************************************)
(**************************************** ***** ****************************************)

Definition deriv_tm_sort {s1 s2} :     Ax s1 s2
                                (*------------------- sort axiom *)
                                →   ⊢ ` s1 : ` s2.
econstructor; eauto. Qed.

Definition deriv_tm_fvar {x A s} :    ⊢ A : ` s
                                (*------------------- free var *)
                                →   ⊢ x ^^ A : A.
econstructor; eauto. Qed.

Definition deriv_tm_pi {A B s1 s2} : Rl s1 s2
                                  →    ⊢ A : ` s1 →     (ℵ_ x : A, ⊢ B ⟨ ↜ x ⟩ : ` s2)
                                  (*------------------------------------------------------ prod formation *)
                                  →            ⊢ Π[ s1, s2] A, B : ` s2.
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_lam {A B s1 s2 M} :   (ℵ_ x : A, ⊢ M ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩) →     ⊢ Π[s1, s2] A, B : ` s2
                                     (*-------------------------------------------------------------------------- prod intro *)
                                     →                   ⊢ λ[s1, s2] A, M : Π[s1, s2] A, B.
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_app {A B s1 s2 M N} :    ⊢ M : Π[s1, s2] A, B →      ⊢ N : A
                                       (*--------------------------------------------- prod elim *)
                                       →           ⊢ M ∙ N : B ⟨ ↜≔ N ⟩.
econstructor; eauto. Qed.

Definition deriv_tm_cast {A B M H s} : ⊢ M : A →     ⊢ B : ` s →     ⊢ H : A ≡ B
                                    (*---------------------------------------------- explicit conversion *)
                                    →              ⊢ M ‼ H : B.
econstructor; eauto. Qed.

Definition deriv_tm_refl {A B} :    ⊢ A : B
                               (*------------------ reflexive *)
                               →  ⊢ ρ A : A ≡ A.
econstructor; eauto. Qed.

Definition deriv_tm_symm {H A B} :   ⊢ H : A ≡ B
                                 (*------------------ symmetric *)
                                 →  ⊢ σ H : B ≡ A.
econstructor; eauto. Qed.

Definition deriv_tm_tran {H G A B C} :  ⊢ H : A ≡ B →    ⊢ G : B ≡ C
                                     (*----------------------------------- transitive *)
                                     →        ⊢ H ．G : A ≡ C.
econstructor; eauto. Qed.

Definition deriv_tm_beta {M N s1 s2 A B} :               ⊢ (λ[s1, s2] A, M) ∙ N : B
                                         (*---------------------------------------------------------------------- beta reduction *)
                                         →   ⊢ β ((λ[s1, s2] A, M) ∙ N) : ((λ[s1, s2] A, M) ∙ N) ≡ M ⟨ ↜≔ N ⟩.
econstructor; eauto. Qed.

Definition deriv_tm_iota {M A B s H} :   ⊢ M : A →      ⊢ B : ` s →      ⊢ H : A ≡ B
                                     (*--------------------------------------------------- iota reduction *)
                                     →           ⊢ ι (M ‼ H) : M ≡ M ‼ H.
econstructor; eauto. Qed.

Definition deriv_tm_pi {A A' B B' s s' H G} :      ⊢ Π[s, s'] A, B : ` s →         ⊢ Π[s, s'] A', B' : ` s'
                                            →      ⊢ H : A ≡ A'   →     (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩ ≡ B' ⟨ ↜≔ x ‼ H ⟩)
                                            (*-------------------------------------------------------------------------------------- prod equiv. *)
                                            →                 ⊢ (Π≡[s, s'] H, G) : (Π[s, s'] A , B) ≡ (Π[s, s'] A' , B').
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_lam {A A' M M' s s' B B' H G} :     ⊢ λ[s, s'] A, M : B →         ⊢ λ[s, s'] A', M' : B'
                                                  →     ⊢ H : A ≡ A' →     (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : M ⟨ ↜ x ⟩ ≡ M' ⟨ ↜≔ x ‼ H ⟩)
                                                 (*----------------------------------------------------------------------------------- abs equiv. *)
                                                  →              ⊢ (λ≡[s, s'] H, G) : (λ[s, s'] A , M) ≡ (λ[s, s'] A' , M').
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_app {M M' N N' B B' H G} :      ⊢ M ∙ N : B  →       ⊢ M' ∙ N' : B'
                                             →      ⊢ H : M ≡ M' →       ⊢ G : N ≡ N'
                                             (*------------------------------------------------- app equiv.*)
                                             →         ⊢ H ∙≡ G : (M ∙ N) ≡ (M' ∙ N').
econstructor; eauto. Qed.


Definition deriv_cnstr :=
  (@deriv_tm_sort, @deriv_tm_fvar, @deriv_tm_pi, @deriv_tm_lam, @deriv_tm_app, @deriv_tm_cast,
   @deriv_tm_refl, @deriv_tm_symm, @deriv_tm_tran, @deriv_tm_beta, @deriv_tm_iota, @deriv_tm_pi, @deriv_tm_lam, @deriv_tm_app).

Hint Resolve deriv_tm_sort deriv_tm_fvar deriv_tm_pi deriv_tm_lam deriv_tm_app deriv_tm_cast
   deriv_tm_refl deriv_tm_symm deriv_tm_tran deriv_tm_beta deriv_tm_iota deriv_tm_pi deriv_tm_lam deriv_tm_app : core.

Scheme deriv_tm_mut_ind   := Induction for deriv_tm  Sort Prop
  with deriv_tm_mut_ind  := Induction for deriv_tm Sort Prop.

Scheme deriv_tm_mut_rect   := Induction for deriv_tm  Sort Type
  with deriv_tm_mut_rect  := Induction for deriv_tm Sort Type.

Combined Scheme deriv_tm_tm_mut_ind  from deriv_tm_mut_ind,  deriv_tm_mut_ind.
Combined Scheme deriv_tm_tm_mut_rect from deriv_tm_mut_rect, deriv_tm_mut_rect.

Definition deriv_tm_tm_size : (∀ M A, ⊢ M : A → nat) * (∀ M A B, ⊢ M : A ≡ B → nat).
  apply deriv_tm_tm_mut_rect; intros.
  - exact: 0.
  - exact: (1 + H).
  - generate_fvar x A. inst. exact: (1 + H0 + i0).
  - generate_fvar x A. inst. exact: (1 + H0 + i0).
  - exact: (1 + H + H0).
  - exact: (1 + H0 + H1 + H2).
  - exact: (1 + H).
  - exact: (1 + H0).
  - exact: (1 + H0 + H1).
  - exact: (1 + H).
  - exact: (1 + H0 + H1 + H2).
  - generate_fvar x A. inst. exact: (1 + H1 + H2 + H3 + i0).
  - generate_fvar x A. inst. exact: (1 + H1 + H2 + H3 + i0).
  - exact: (1 + H0 + H1 + H2 + H3).
Defined.

Theorem well_founded_deriv_tm_size  : ∀ M A, well_founded (ltof (deriv_tm M A) (fst deriv_tm_tm_size M A)). intros. exact: well_founded_ltof. Qed.
Theorem well_founded_deriv_tm_size : ∀ M A B, well_founded (ltof (deriv_tm M A B) (snd deriv_tm_tm_size M A B)). intros. exact: well_founded_ltof. Qed.

Definition deriv_tm_pack := { M : Tm & { A : Tm & ⊢ M : A } }.
Definition mk_deriv_tm_pack (M A : Tm) (H : ⊢ M : A) : deriv_tm_pack := (existT _ M (existT _ A H)).
Definition deriv_tm_pack_apply {B} (f : ∀ M A (H : ⊢ M : A), B M A H) (p : deriv_tm_pack) : B (projT1 p) (projT1 (projT2 p)) (projT2 (projT2 p)) := f (projT1 p) (projT1 (projT2 p)) (projT2 (projT2 p)).
Definition deriv_tm_pack_size := deriv_tm_pack_apply (fst deriv_tm_tm_size).
Definition deriv_tm_pack_comp {B} (f : ∀ d : deriv_tm_pack, B d) (M A : Tm) (H : ⊢ M : A) : B (existT _ M (existT _ A H)) := f (existT _ M (existT _ A H)).


Lemma wf_deriv_tm_pack_ind : ∀ P : deriv_tm_pack → Prop, (∀ D : deriv_tm_pack, (∀ D' : deriv_tm_pack, (deriv_tm_pack_size D' < deriv_tm_pack_size D)%coq_nat → P D') → P D) → ∀ D : deriv_tm_pack, P D.
  apply well_founded_ind, well_founded_ltof.
Qed.

Corollary wf_deriv_tm_ind : ∀ (P : ∀ M A : Tm, ⊢ M : A → Prop), (∀ M A : Tm, ∀ H : ⊢ M : A, (∀ M' A' : Tm, ∀ H' : ⊢ M' : A', ((fst deriv_tm_tm_size M' A' H') < (fst deriv_tm_tm_size M A H))%coq_nat → P M' A' H') → P M A H) → ∀ M A : Tm, ∀ H : ⊢ M : A, P M A H.
Admitted.

Corollary wf_deriv_tm_ind : ∀ (P : ∀ M A : Tm, ⊢ M : A → Type), (∀ M A : Tm, ∀ H : ⊢ M : A, (∀ M' A' : Tm, ∀ H' : ⊢ M' : A', ((fst deriv_tm_tm_size M' A' H') < (fst deriv_tm_tm_size M A H))%coq_nat → P M' A' H') → P M A H) → ∀ M A : Tm, ∀ H : ⊢ M : A, P M A H.
Admitted.

Corollary wf_deriv_tm_ind : ∀ (P : ∀ M A B, ⊢ M : A ≡ B → Prop), (∀ M A B, ∀ H : ⊢ M : A ≡ B, (∀ M' A' B', ∀ H' : ⊢ M' : A' ≡ B', ((snd deriv_tm_tm_size M' A' B' H') < (snd deriv_tm_tm_size M A B H))%coq_nat → P M' A' B' H') → P M A B H) → ∀ M A B, ∀ H : ⊢ M : A ≡ B, P M A B H.
Admitted.



(**************************************************************************************************)
(**************************************************************************************************)
(******************************************** THEOREMS ********************************************)
(**************************************************************************************************)
(**************************************************************************************************)


Notation  semitype A := ({ s : Sorts | A = ` s } + { s : Sorts & ⊢ A : ` s })%type.
Notation    typed  A := ({ B : Tm & ⊢ A : B }).
Notation    proves H := (∃ A B, ⊢ H : A ≡ B).
Notation   is_type A := (∃ B, ⊢ B : A).
Notation "⊢ M = N"     := (∃ H, ⊢ H : M ≡ N)  (at level 80, M, N at level 30, no associativity).
Notation "⊢ A : B : C" := (⊢ A : B ∧ ⊢ B : C) (at level 80, A, B, C at level 30, no associativity).


Theorem tm_tm_deriv_implies_local_closedness : (∀ M A  , ⊢ M : A     → 0 ≻ M) ∧
                                                (∀ H A B, ⊢ H : A ≡ B → 0 ≻ H).
  apply deriv_tm_tm_mut_ind=> /= *; apply lc_implies_local_closedness; immediate; intuition; apply local_closedness_implies_lc;
  first [ eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box
        | reverts; repeat (
                match goal with
                | [ |- ?n ≻ ?X -> _ ] => (move/(fst tm_tm_local_closednessP) => /= ? || move/(snd tm_tm_local_closednessP) => /= ?)
                | [ |- ?n ≻ ?X ] => (apply/(fst tm_tm_local_closednessP) || apply/(snd tm_tm_local_closednessP)); simpl
                | [ |- ?n -> _ ] => intro
                end); lia ].
Qed.

Definition  tm_deriv_implies_local_closedness := fst tm_tm_deriv_implies_local_closedness.
Definition tm_deriv_implies_local_closedness := snd tm_tm_deriv_implies_local_closedness.

Local Hint Resolve tm_deriv_implies_local_closedness tm_deriv_implies_local_closedness : core.


Theorem typed_hsubstitution : (∀ M A,    ⊢ M : A      → ∀ N B, ⊢ N : B → ∀ x, ⊢ M [h| mk_fvar x B ≔ N  ] : A [h| mk_fvar x B ≔ N ]) *
                              (∀ H A A', ⊢ H : A ≡ A' → ∀ N B, ⊢ N : B → ∀ x, ⊢ H [h| mk_fvar x B ≔= N ] : A [h| mk_fvar x B ≔ N ] ≡ A' [h| mk_fvar x B ≔ N ]).
Proof using Type with eauto.
  apply deriv_tm_tm_mut_rect=> //=; intros; eauto;
  first (open_solve; simplify; rewrite (fst not_hfv_implies_idempotent_hsubst); eauto);
    try (rewrite (fst tm_tm_open_tm_hsubst_is_hsubst_open_tm); eauto);
    eapply deriv_cnstr; eauto; econstructor=> y *.

  - rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious.
  - rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)... rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious.

  - enough ((mk_fvar y (A [h| mk_fvar x B0 ≔ N])) ‼ H [h| mk_fvar x B0 ≔= N] = ((mk_fvar y A) ‼ H) [h| mk_fvar x B0 ≔ N]). rw.
    rewrite -(snd tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_tm_hsubst_is_hsubst_open_tm)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious. given (y ≠ x) by obvious. open_solve. obvious.
  - enough ((mk_fvar y (A [h| mk_fvar x B0 ≔ N])) ‼ H [h| mk_fvar x B0 ≔= N] = ((mk_fvar y A) ‼ H) [h| mk_fvar x B0 ≔ N]). rw.
    rewrite -(snd tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_tm_hsubst_is_hsubst_open_tm)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious. given (y ≠ x) by obvious. open_solve. obvious.

  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Qed.


Lemma tm_unique : ∀ H A B, ⊢ H : A ≡ B → ∀ C D, ⊢ H : C ≡ D → A = C ∧ B = D.
  move=> H A B. elim; obvious iter 1 using deriv_tm; try (generate_fvar x A0); inst; do 2? (simplify; subst); immediate; inst;
      first [ given (B0 ⟨ ↜ mk_fvar x A1 ⟩ = B1 ⟨ ↜ mk_fvar x A1 ⟩ ∧ B' ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩ = B'0 ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩) => [[]]
          | given (M ⟨ ↜ mk_fvar x A1 ⟩ = M0 ⟨ ↜ mk_fvar x A1 ⟩ ∧ M' ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩ = M'0 ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩) => [[]]].
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. eapply tm_tm_open_inj. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto. eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. use_hypothesis. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. eapply tm_tm_open_inj. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto. eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. use_hypothesis. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.
Qed.


Theorem typed_substitution : (∀ M A,    ⊢ M : A      → ∀ N B, ⊢ N : B → ∀ x, mk_fvar x B ∉ tm_hafv M → mk_fvar x B ∉ tm_hafv A  → ⊢ M [ mk_fvar x B ≔ N  ] : A [ mk_fvar x B ≔ N  ]) *
                             (∀ H A A', ⊢ H : A ≡ A' → ∀ N B, ⊢ N : B → ∀ x, mk_fvar x B ∉ tm_hafv H → mk_fvar x B ∉ tm_hafv A → mk_fvar x B ∉ tm_hafv A' → ⊢ H [ mk_fvar x B ≔= N ] : A [ mk_fvar x B ≔ N  ] ≡ A' [ mk_fvar x B ≔ N ]).
  split; move=> *.
  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). apply typed_hsubstitution; eauto.
  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). rewrite -(snd tm_tm_hsubst_as_subst); eauto. apply typed_hsubstitution; eauto.
Qed.


Lemma typed_open_implies_typed_open_subst : (∀ M A B x, ⊢ M ⟨ ↜ mk_fvar x B ⟩ : A ⟨ ↜ mk_fvar x B ⟩
                                                       → ∀ N, ⊢ N : B → mk_fvar x B ∉ tm_hafv M → mk_fvar x B ∉ tm_hafv A
                                                       → ⊢ M ⟨  ↜ mk_fvar x B ≔ N ⟩ : A ⟨  ↜ mk_fvar x B ≔ N ⟩).
  intros. apply typed_substitution; eauto; by apply tm_tm_hafv_ignores_open.
Qed.

Lemma tm_typing : ∀ H A B, ⊢ H : A ≡ B -> typed A * typed B.
  move=> H A B. elim; obvious. exists B0.
  simplify using deriv_tm. revert_top.
  simplify using deriv_tm=> *.
  generate_fvar x A1.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar x A1)); try (apply tm_tm_in_fv_implies_freshness; eauto).
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar x A1)); try (apply tm_tm_in_fv_implies_freshness; eauto).
  inst.
  eapply typed_open_implies_typed_open_subst; eauto.
Qed.

Lemma typed_cofinite_open_implies_open_tm : (∀ M N A B, (ℵ_ x : B, ⊢ M ⟨ ↜ x ⟩ : A ⟨ ↜ x ⟩) → ⊢ N : B → ⊢ M ⟨  ↜≔ N ⟩ : A ⟨  ↜≔ N ⟩).
  intros. simplify.
  generate_fvar v B.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar v B)).
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar v B)).
  inst. apply typed_open_implies_typed_open_subst; eauto.
  apply tm_tm_in_fv_implies_freshness; eauto.
  apply tm_tm_in_fv_implies_freshness; eauto.
Qed.

Theorem type_correct : (∀ M A, ⊢ M : A → semitype A).
  apply deriv_tm_rect; obvious;
    do 2 revert_top; simplify using deriv_tm;
    right; exists x0; given (∀ N, ` x0 = ` x0 ⟨ ↜≔ N ⟩) => Q;
    rewrite (Q N);
    eapply typed_cofinite_open_implies_open_tm; eauto; econstructor; eauto.
Qed.


Corollary  tm_tm_deriv_type_implies_local_closedness : (∀ M A  , ⊢ M : A     → 0 ≻ A) ∧
                                                        (∀ H A B, ⊢ H : A ≡ B → 0 ≻ A ∧ 0 ≻ B).
  split.
  - move=> M A /type_correct. obvious.
  - move=> H A B /tm_typing ?. obvious.
  Unshelve. all: apply choose_annotated_box; eauto.
Qed.

Lemma tm_tm_open_tm_subst_is_subst_open_tm : (∀ M : Tm,  ∀ N L n x, n ≻ L → M ⟨ n ↜≔  N ⟩ [ x ≔  L ] =  M [ x ≔  L ] ⟨ n ↜≔  N [ x ≔ L ] ⟩ ) ∧
                                              (∀ M : Tm, ∀ N L n x, n ≻ L → M ⟨ n ↜≔= N ⟩ [ x ≔= L ] =  M [ x ≔= L ] ⟨ n ↜≔= N [ x ≔ L ] ⟩ ).
  apply tm_tm_mut_ind; crush; repeat open_solve; symmetry; by eapply tm_tm_local_closedness_open_tm.
Qed.


Lemma tm_tm_deriv_open_implies_cofinite : (∀ M B      x A s, ⊢ A : ` s → mk_fvar x A ∉ tm_hfv M ∪ tm_hfv B
                                                           → ⊢ M ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩
                                                           → (ℵ_ x : A, ⊢ M ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩)) *
                                           (∀ G M M' H x A s, ⊢ A : ` s → mk_fvar x A ∉ tm_hfv G ∪ tm_hfv H ∪ tm_hfv M ∪ tm_hfv M'
                                                           → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : M ⟨ ↜ mk_fvar x A ⟩ ≡ M' ⟨ ↜≔ mk_fvar x A ‼ H ⟩
                                                           → (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : M ⟨ ↜ x ⟩ ≡ M' ⟨ ↜≔ x ‼ H ⟩)).
  split.

  move=> M B x A H1 H2 H3. econstructor=> y H4.
  have: ⊢ M ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A  ]  : B ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A ].
    apply typed_substitution; eauto. econstructor; eauto. apply tm_tm_hafv_ignores_open; eauto.  move/(fst tm_tm_hafv_sub_hfv); eauto. apply tm_tm_hafv_ignores_open; move/(fst tm_tm_hafv_sub_hfv); eauto.
  do 2 rewrite (fst tm_tm_rename_is_subst_fvar).
  bind (fst tm_tm_deriv_implies_local_closedness _ _ X) noeqn as H5.
  given (0 ≻ B ⟨ ↜ mk_fvar x A ⟩) as H6 by (eapply (fst tm_tm_deriv_type_implies_local_closedness); eauto).
  rewrite (rename_unfold _ _ H5).
  rewrite (rename_unfold _ _ H6).
  do 2 rewrite -open_double_perm.
  case_eqp on x y.
  - do 2 rewrite close_open_is_open. do 2 rewrite open_idempotent. done.
  - given ((mk_fvar x A) ≠ (mk_fvar y A)) as E' by (case; eauto).
    given (0 ≻ M ⟨ ↜ mk_fvar y A ⟩) as H7 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ B ⟨ ↜ mk_fvar y A ⟩) as H8 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    rewrite -(rename_unfold _ _ H7).
    rewrite -(rename_unfold _ _ H8).
    do 2 rewrite -(fst tm_tm_rename_is_subst_fvar).
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.

  move=> G M M' H x A s H1 H2 H3. econstructor=> y H4. repeat split_not_in_union.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar y A)). rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar y A)) in H3.
  have: ⊢ G ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔= mk_fvar y A  ]  : M ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A ] ≡ M' ⟨  ↜ mk_fvar y A ⟩ [ mk_fvar y A ≔ mk_fvar x A ‼ H ] [ mk_fvar x A ≔ mk_fvar y A ].
    apply typed_substitution; eauto. econstructor; eauto. apply tm_tm_hafv_ignores_open; eauto. move/(snd tm_tm_hafv_sub_hfv); eauto. apply tm_tm_hafv_ignores_open; move/(fst tm_tm_hafv_sub_hfv); eauto. admit.
  rewrite (snd tm_tm_rename_is_subst_fvar).
  do 2 rewrite (fst tm_tm_rename_is_subst_fvar).
  bind (tm_deriv_implies_local_closedness H3) noeqn as Q1.
  given (0 ≻ M  ⟨ ↜ mk_fvar x A ⟩) as Q2 by (eapply (snd tm_tm_deriv_type_implies_local_closedness); eauto).
  given (0 ≻ M' ⟨  ↜ mk_fvar y A ≔ mk_fvar x A ‼ H ⟩) as Q3 by (eapply (snd tm_tm_deriv_type_implies_local_closedness); eauto).
  rewrite (rename_unfold _ _ Q1). rewrite (rename_unfold _ _ Q2). rewrite (rename_unfold _ _ Q3).
  do 2 rewrite -open_double_perm.
  case_eqp on x y.
  - do 3 rewrite close_open_is_open. do 2 rewrite open_idempotent. rewrite -(fst tm_tm_open_tm_is_open_subst).  admit. admit.
  - given ((mk_fvar x A) ≠ (mk_fvar y A)) as E' by (case; eauto).
    given (0 ≻ G ⟨ ↜ mk_fvar y A ⟩) as Q4 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ M ⟨ ↜ mk_fvar y A ⟩) as Q5 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ M' ⟨  ↜ mk_fvar y A ≔ mk_fvar x A ‼ H ⟩) as Q6 by admit.
    rewrite -(rename_unfold _ _ Q4). rewrite -(rename_unfold _ _ Q5). rewrite -(rename_unfold _ _ Q6).
    rewrite -(snd tm_tm_rename_is_subst_fvar). do 2 rewrite -(fst tm_tm_rename_is_subst_fvar).
    rewrite (snd is_fresh_implies_idempotent_subst); eauto.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite -(fst tm_tm_open_tm_is_open_subst).
    rewrite (fst tm_tm_open_tm_subst_is_subst_open_tm). simpl. rewrite eq_refl.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite (snd is_fresh_implies_idempotent_subst); eauto.
    rewrite -(fst tm_tm_open_tm_is_open_subst).
    done.

    apply/tm_freshnessP /fin_inP. eauto.
    move/(snd tm_tm_fv_sub_hfv); eauto.
    move/(fst tm_tm_fv_sub_hfv); eauto.
    eauto.
    apply/tm_freshnessP /fin_inP. eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(snd tm_tm_fv_sub_hfv); eauto.
    apply/tm_freshnessP /fin_inP. eauto.
    apply/tm_freshnessP /fin_inP. eauto.
  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Admitted.


End PTSO_DEF.

Declare Scope PTSO_scope.
Delimit Scope PTSO_scope with F.
Open Scope PTSO_scope.

Notation "` I"     := (tm_sort I)   (at level 1)  : PTSO_scope.
Notation "♭ N"     := (tm_bvar _ N)   (at level 1)  : PTSO_scope.
Notation "X ^^ A"  := (tm_fvar (annotated_unfinite A X)) (at level 10)  : PTSO_scope.
Notation "A ‼ B"   := (tm_cast A B) (at level 15, left  associativity) : PTSO_scope.
Notation "M ∙ N"   := (tm_app M N) (at level 15, left  associativity) : PTSO_scope.
Notation "'λ' [ S , T ] A ,  B" := (tm_binder (binder_lambda _ S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'Π' [ S , T ] A ,  B" := (tm_binder (binder_pi _ S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.


Notation "'ρ' I"   := (tm_refl I)                  (at level 6)  : PTSO_scope.
Notation "'σ' N"   := (tm_symm N)                  (at level 6)  : PTSO_scope.
Notation "M ． N"   := (tm_tran M N)                (at level 25, left associativity)  : PTSO_scope.
Notation "'β' M"   := (tm_beta M)                  (at level 6) : PTSO_scope.
Notation "'ι' M"   := (tm_iota M)                  (at level 6) : PTSO_scope.
Notation "M ∙≡ N"  := (tm_app M N)                 (at level 15, left  associativity) : PTSO_scope.
Notation "'λ≡' A ,  B" := (tm_binder binder_lambda A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'Π≡' A ,  B" := (tm_binder binder_pi     A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'λ≡' [ S , T ] A ,  B" := (tm_binder (binder_lambda _ S T) A B) (at level 20, A at level 200, right associativity) : PTSO_scope.
Notation "'Π≡' [ S , T ] A ,  B" := (tm_binder (binder_pi _ S T)     A B) (at level 20, A at level 200, right associativity) : PTSO_scope.


Notation free_var S a := (@Annotated V (Tm S) a).
Notation fvar S       := (@Annotated_box V (Tm S)).
Notation mk_fvar v a  := (annotated_box_unfinite a v).

Notation  tm_subst M x X := (tm_subst_  (fun y A _ => y ^^ A) M x X).
Notation tm_subst M x X := (tm_subst_ (fun y A _ => y ^^ A) M x X).

Notation  tm_hsubst M x X := (tm_subst_  (fun y _ A => y ^^ A) M x X).
Notation tm_hsubst M x X := (tm_subst_ (fun y _ A => y ^^ A) M x X).

Notation "M [   x ≔  X ]" := ( tm_subst M x X) (at level 5, left associativity) : PTSO_scope.
Notation "M [   x ≔= X ]" := (tm_subst M x X) (at level 5, left associativity) : PTSO_scope.

Notation "M [h| x ≔  X ]" := ( tm_hsubst M x X) (at level 5, left associativity) : PTSO_scope.
Notation "M [h| x ≔= X ]" := (tm_hsubst M x X) (at level 5, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜ x ≔ N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜ x ≔ N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜ x ≔= N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜ x ≔= N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSO_scope.

Notation tm_open_fvar := (tm_open fvar_as_tm).
Notation tm_open_tm   := (tm_open (fun x => x)).

Notation tm_open_fvar := (tm_open fvar_as_tm).
Notation tm_open_tm   := (tm_open (fun x => x)).

Notation "M ⟨ k ↜≔ N ⟩" := (tm_open_tm k N M) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜≔ N ⟩" := (tm_open_tm 0 N M) (at level 10, left associativity) : PTSO_scope.

Notation "M ⟨ k ↜≔= N ⟩" := (tm_open_tm k N M) (at level 10, left associativity) : PTSO_scope.
Notation "M ⟨   ↜≔= N ⟩" := (tm_open_tm 0 N M) (at level 10, left associativity) : PTSO_scope.

Notation "S ⊢ t : T"     := (@deriv_tm  S t T)      (at level 80, t, T at level 30, no associativity).
Notation "S ⊢ H : M ≡ N" := (@deriv_tm S H M N)    (at level 80, H, M, N at level 30, no associativity).
Notation "S ⊢ M = N"     := ({ H : Tm S & S ⊢ H : M ≡ N })    (at level 80, M, N at level 30, no associativity).
Notation "S ⊢ A : B : C" := (S ⊢ A : B * S ⊢ B : C) (at level 80, A, B, C at level 30, no associativity).

Notation     tm_fv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x _ => {{ x }}    ) M).
Notation    tm_hfv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x y => {{ x }} ∪ y) M).
Notation   tm_hafv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun _ y =>           y) M).

Notation     tm_fv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x _ => {{ x }}    ) M).
Notation    tm_hfv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun x y => {{ x }} ∪ y) M).
Notation   tm_hafv M := (tm_fv_ (fun x y => {{ x }} ∪ y) (fun _ y =>           y) M).


Ltac gather_fvars S :=
  let A := gather_fin_with (fun x : fin (fvar S) => x) in
  let B := gather_fin_with (fun x : Tm S => tm_fv x) in
  let C := gather_fin_with (fun x : Tm S => tm_fv x) in
  let D := gather_fin_with (fun x : Tm S => tm_hafv x) in
  let E := gather_fin_with (fun x : Tm S => tm_hafv x) in
  constr:(A ∪ B ∪ C ∪ D ∪ E).

Ltac generate_fvar S x A :=
  let Z := gather_fvars S in
  let P := fresh "P" in
  move: (choose_annotated_unfinite A Z) => [x P];
  repeat split_not_in_union.

Inductive LF := LF_Type | LF_Kind.
Inductive LF_Ax : LF → LF → Prop := | LF_Ax_Type_Kind : LF_Ax LF_Type LF_Kind.
Inductive LF_Rl : LF → LF → Prop := | LF_Rl_Type_Type : LF_Rl LF_Type LF_Type | LF_Rl_Type_Kind : LF_Rl LF_Type LF_Kind.

Definition LF_eq (x y : LF): bool :=
  match x, y with
  | LF_Type, LF_Type => true
  | LF_Kind, LF_Kind => true
  | _, _ => false
  end.

Lemma LF_eqP : Equality.axiom LF_eq.
  case=> [] [] /=; econstructor; done.
Qed.

HB.instance Definition _ := hasDecEq.Build LF LF_eqP.
HB.instance Definition _ := isPTS.Build LF LF_Ax LF_Rl.


Definition sentinal_lf (A : Tm LF) := mk_fvar (projT1 (choose_annotated_unfinite (V:=V) A {})) A.

(* Only makes sense on derivable terms *)
Inductive tm_ord_p : Tm LF → nat → Type :=
  | tm_ord_p_sort {s} : tm_ord_p ` s 0
  | tm_ord_p_bvar {n} : tm_ord_p ♭ n 0
  | tm_ord_p_fvar {x A} {n} : tm_ord_p A n → tm_ord_p (x ^^ A) n
  | tm_ord_p_app {M N} {m n}: tm_ord_p M m → tm_ord_p N n → tm_ord_p (M ∙ N) (maxn m n)
  | tm_ord_p_cast {M H} {m h}: tm_ord_p M m → tm_ord_p H h → tm_ord_p (M ‼ H) (maxn m h)
  | tm_ord_p_lam_tk {A N} {m n}: tm_ord_p A m → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (N ⟨ ↜ mk_fvar x A ⟩) n) → tm_ord_p (λ[ LF_Type , LF_Kind ] A , N) (maxn (1 + m) n)
  | tm_ord_p_lam_tt {A N} {m n}: tm_ord_p A m → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (N ⟨ ↜ mk_fvar x A ⟩) n) → tm_ord_p (λ[ LF_Type , LF_Type ] A , N) (maxn m n)
  | tm_ord_p_pi_tk {A N} {m n}: tm_ord_p A m → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (N ⟨ ↜ mk_fvar x A ⟩) n) → tm_ord_p (Π[ LF_Type , LF_Kind ] A , N) (maxn (1 + m) n)
  | tm_ord_p_pi_tt {A N} {m n}: tm_ord_p A m → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (N ⟨ ↜ mk_fvar x A ⟩) n) → tm_ord_p (Π[ LF_Type , LF_Type ] A , N) (maxn m n)
with tm_ord_p : Tm LF → nat → Type :=
  | tm_ord_p_refl {M} {m} : tm_ord_p M m → tm_ord_p (ρ M) m
  | tm_ord_p_symm {M} {m} : tm_ord_p M m → tm_ord_p (σ M) m
  | tm_ord_p_beta {M} {m} : tm_ord_p M m → tm_ord_p (β M) m
  | tm_ord_p_iota {M} {m} : tm_ord_p M m → tm_ord_p (ι M) m
  | tm_ord_p_tran {G H} {g h}: tm_ord_p G g → tm_ord_p H h → tm_ord_p (G ． H) (maxn g h)
  | tm_ord_p_app {G H} {g h}: tm_ord_p G g → tm_ord_p H h → tm_ord_p (G ∙≡ H) (maxn g h)
  | tm_ord_p_lam_tk {A A'} {G H} {g h} : tm_ord_p G g → LF ⊢ H : A ≡ A' → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (H ⟨ ↜ mk_fvar x A ⟩) h) → tm_ord_p (λ≡[ LF_Type , LF_Kind ] H , G) (maxn (1 + h) g)
  | tm_ord_p_lam_tt {A A'} {G H} {g h} : tm_ord_p G g → LF ⊢ H : A ≡ A' → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (H ⟨ ↜ mk_fvar x A ⟩) h) → tm_ord_p (λ≡[ LF_Type , LF_Type ] H , G) (maxn h g)
  | tm_ord_p_pi_tk {A A'} {G H} {g h} : tm_ord_p G g → LF ⊢ H : A ≡ A' → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (H ⟨ ↜ mk_fvar x A ⟩) h) → tm_ord_p (Π≡[ LF_Type , LF_Kind ] H , G) (maxn (1 + h) g)
  | tm_ord_p_pi_tt {A A'} {G H} {g h} : tm_ord_p G g → LF ⊢ H : A ≡ A' → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → tm_ord_p (H ⟨ ↜ mk_fvar x A ⟩) h) → tm_ord_p (Π≡[ LF_Type , LF_Type ] H , G) (maxn h g).

Local Hint Constructors tm_ord_p tm_ord_p.

Scheme tm_ord_mut_ind   := Induction for tm_ord_p  Sort Prop
  with tm_ord_mut_ind  := Induction for tm_ord_p Sort Prop.

Scheme tm_ord_mut_rect   := Induction for tm_ord_p  Sort Type
  with tm_ord_mut_rect  := Induction for tm_ord_p Sort Type.

Combined Scheme tm_tm_ord_mut_ind  from tm_ord_mut_ind,  tm_ord_mut_ind.
Combined Scheme tm_tm_ord_mut_rect  from tm_ord_mut_rect,  tm_ord_mut_rect.

(*
Fixpoint tm_ord (M : Tm LF) : nat :=
  match M with
  | ` s    => 0
  | ♭ n    => 0
  | x ^^ A => tm_ord A
  | M ∙ N  => maxn (tm_ord M) (tm_ord N)
  | M ‼ H  => maxn (tm_ord M) (tm_ord H)
  | λ[ LF_Type , LF_Kind ] M , N => maxn (1 + tm_ord M) (tm_ord (N ⟨ ↜ sentinal_lf M ⟩))
  | λ[ _ , _ ] M , N => maxn (tm_ord M) (tm_ord N)
  | Π[ LF_Type , LF_Kind ] M , N => maxn (1 + tm_ord M) (tm_ord N)
  | Π[ _ , _ ] M , N => maxn (tm_ord M) (tm_ord N)
 end
with tm_ord (H : Tm LF) : nat :=
  match H with
  | ρ M    => tm_ord M
  | σ H    => tm_ord H
  | β M    => tm_ord M
  | ι M    => tm_ord M
  | H ． G => maxn (tm_ord H) (tm_ord G)
  | H ∙≡ G => maxn (tm_ord H) (tm_ord G)
  | λ≡[ LF_Type , LF_Kind ] H , G => maxn (1 + tm_ord H) (tm_ord G)
  | λ≡[ _ , _ ] H , G => maxn (tm_ord H) (tm_ord G)
  | Π≡[ LF_Type , LF_Kind ] H , G => maxn (1 + tm_ord H) (tm_ord G)
  | Π≡[ _ , _ ] H , G => maxn (tm_ord H) (tm_ord G)
  end.
*)


Lemma tm_ord_p_functional : (∀ M m, tm_ord_p  M m → ∀ n, tm_ord_p  M n → m = n) ∧
                              (∀ M m, tm_ord_p  M m → ∀ n, tm_ord_p  M n → m = n).
  apply tm_tm_ord_mut_ind=> //=; intros; simplify using (tm_ord_p, tm_ord_p); eauto; generate_fvar LF x A;
                            try (case: (tm_unique d X1); subst_top_all); crush.
Qed.

Lemma tm_ord_p_open : (∀ M m n x A, tm_ord_p   (M ⟨ n ↜ mk_fvar x A ⟩) m → ∀ y, tm_ord_p (M ⟨ n ↜ mk_fvar y A ⟩) m) *
                      (∀ M m n x A, tm_ord_p  (M ⟨ n ↜ mk_fvar x A ⟩) m → ∀ y, tm_ord_p (M ⟨ n ↜ mk_fvar y A ⟩) m).
Admitted.


Lemma tm_ord_p_dec : (∀ M A,   LF ⊢ M : A     → { n : nat & tm_ord_p  M n }) *
                     (∀ M A B, LF ⊢ M : A ≡ B → { n : nat & tm_ord_p M n }).
  apply deriv_tm_tm_mut_rect=> //=; intros; repeat simplify.
  - obvious.
  - obvious.
  - destruct s1, s2.
    generate_fvar LF y A. inst. simplify.
    exists (maxn x x0). econstructor. done. intros. inst. simplify.
    move: (fst tm_ord_p_open _ _ _ _ _ t0 x1) => H'.
    move: (fst tm_ord_p_functional _ _ t1 _ H'). subst_top. done.
    generate_fvar LF y A. inst. simplify.
    exists (maxn (1 + x) x0). econstructor. done. intros. inst. simplify.
    move: (fst tm_ord_p_open _ _ _ _ _ t0 x1) => H'.
    move: (fst tm_ord_p_functional _ _ t1 _ H'). subst_top. done.
    exfalso. inversion r.
    exfalso. inversion r.
  - destruct s1, s2.
    simplify using tm_ord_p. generate_fvar LF y A. inst. simplify.
    exists (maxn m x). econstructor. done. intros. inst. simplify.
    move: (fst tm_ord_p_open _ _ _ _ _ t x0) => H'. done.
    simplify using tm_ord_p. generate_fvar LF y A. inst. simplify.
    exists (maxn (1 + m) x). econstructor. done. intros. inst. simplify.
    move: (fst tm_ord_p_open _ _ _ _ _ t x0) => H'. done.
    simplify using tm_ord_p. simplify using tm_ord_p.
  -obvious.
  -obvious.
  -obvious.
  -obvious.
  -obvious.
  -admit.
  -obvious.
  -admit.
  -admit.
  -obvious.
Admitted.


Lemma reallydude : (∀ M A, LF ⊢ M : A → ∀ m, tm_ord_p M m → ∀ a, tm_ord_p A a → a <= m ) ∧
                   (∀ M A B, LF ⊢ M : A ≡ B → ∀ m, tm_ord_p M m → ∀ a, tm_ord_p A a → ∀ b, tm_ord_p B b → a <= m ∧ b <= m).
  apply deriv_tm_tm_mut_ind=> //=; intros.
  - obvious using (@Ax LF, tm_ord_p).
  - inversion X; subst. by rewrite (fst tm_ord_p_functional _ _ X0 _ X1).
  - destruct s1, s2; by simplify using tm_ord_p.
  - destruct s1, s2; simplify using tm_ord_p.
    + inversion X; subst. generate_fvar LF x A. inst. inst. move: (fst tm_ord_p_functional _ _ X1 _ X0)=> ->. lia.
    + inversion X; subst. generate_fvar LF x A. inst. inst. move: (fst tm_ord_p_functional _ _ X1 _ X0)=> ->. lia.
  - inversion X; subst. move: (H _ X1). admit.
  - inversion X; subst.
    bind (tm_typing d1) noeqn. move => [[? d2] _].
    bind (fst tm_ord_p_dec _ _ d2) noeqn. move=> [b ?].  inst. lia.
  - inversion X; subst.
    bind* (fst tm_ord_p_functional _ _ X0 _ X1) noeqn; subst.
    bind* (fst tm_ord_p_functional _ _ X1 _ X2) noeqn; subst.
    done.
Admitted.

Ltac destruct_fvar L :=
  match goal with
  | [ H : fvar L |- _ ] => let x := fresh "x" in
                         let P := fresh "H" in
                         destruct H as [z P]; destruct P
  | [ H : free_var L ?E  |- _ ] => destruct H
  end.



Lemma not_top : (∀ M A, LF ⊢ M : A → LF ⊢ A : ` LF_Type → ∀ m, tm_ord_p M m → tm_ord_p A m).
 (* Mostly true, however, a non-dependent arrow (therefore not increasing its order) can be inhabitted
    by a term which applies that high-order order argument producing a lower-order result,
    This theorem /only/ fails at application *)
Abort.

Lemma foo : (∀ H A B, LF ⊢ H : A ≡ B → ∀ m, tm_ord_p A m → tm_ord_p B m).
 (* No because β on constant functions! *)
Abort.

Inductive SF := SF_Type of nat | SF_Kind of nat.
Inductive SF_Ax : SF → SF → Prop := | SF_Ax_Type_Kind {n} : SF_Ax (SF_Type n) (SF_Kind n).
Inductive SF_Rl : SF → SF → Prop := | SF_Rl_Type_Type {m n} : SF_Rl (SF_Type m) (SF_Type n) | SF_Rl_Type_Kind {m n} : m <= n → SF_Rl (SF_Type m) (SF_Kind n).

Definition SF_eq (x y : SF): bool :=
  match x, y with
  | SF_Type n, SF_Type m => n == m
  | SF_Kind n, SF_Kind m => n == m
  | _, _ => false
  end.

Lemma SF_eqP : Equality.axiom SF_eq.
  case=> [] ? [] //= *; try case_eqp; econstructor; obvious.
Qed.

HB.instance Definition _ := hasDecEq.Build SF SF_eqP.
HB.instance Definition _ := isPTS.Build SF SF_Ax SF_Rl.

(*
      0        0        1    2
∀ x : A, ∀ y : A, ∀ p : P x, ⋆
λ x : A, λ y : A, λ p : P x, ⊤

ord(∀ x : A, B) = M
    ord(A)   M
∀ x : A,     B

ord(A) <= M
*)

Lemma tm_strat : (∀ M A,   LF ⊢ M : A     → ∀ m, tm_ord_p  M m → Tm SF)
with tm_strat : (∀ M A B, LF ⊢ M : A ≡ B → ∀ m, tm_ord_p M m → Tm SF).
  apply wf_deriv_tm_ind.
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - exact: (` (SF_Type m)).
  - inversion X0; subst. exact: (x ^^ (X m X1)).
  - inversion X1; subst; eapply tm_binder.
    + eapply (binder_pi _ (SF_Type m0) (SF_Kind (maxn (1 + m0) n))).
      eapply X; eauto.
      generate_fvar LF x A. eapply X0; eauto.
    + eapply (binder_pi _ (SF_Type m0) (SF_Type n)).
      eapply X; eauto.
      generate_fvar LF x A. eapply X0; eauto.
  - inversion X1; subst.

    + inversion d0; subst. generate_fvar LF x A. inst. bind (fst tm_ord_p_dec _ _ i1) noeqn. move=> [n' Ho]. eapply tm_binder.
      eapply (binder_lambda _ (SF_Type m0) (SF_Kind (maxn (1 + m0) n'))).
      apply





Fixpoint tm_strat (M : Tm LF) (n : nat) : Tm SF :=
  match M with
  | ` LF_Type => ` (SF_Type n)
  | ` LF_Kind => ` (SF_Kind n)
  | ♭ n       => ♭ n
  | x ^^ A    => x ^^ (tm_strat A n)
  | M ∙ N     => (tm_strat M n) ∙ (tm_strat N n)
  | M ‼ H     => (tm_strat M n) ‼ (tm_strat H n)
  | λ[ LF_Type, LF_Kind ] A , B => λ[ SF_Type (tm_ord A), SF_Kind n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | λ[ LF_Type, LF_Type ] A , B => λ[ SF_Type (tm_ord A), SF_Type (tm_ord (B ⟨ ↜≔ A ⟩)) ] (tm_strat A (tm_ord A)), (tm_strat B (tm_ord (B ⟨ ↜≔ A ⟩)))
  | λ[ LF_Kind, LF_Kind ] A , B => λ[ SF_Kind (tm_ord A), SF_Kind n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | λ[ LF_Kind, LF_Type ] A , B => λ[ SF_Kind (tm_ord A), SF_Type n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π[ LF_Type, LF_Kind ] A , B => Π[ SF_Type (tm_ord A), SF_Kind n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π[ LF_Type, LF_Type ] A , B => Π[ SF_Type (tm_ord A), SF_Type (tm_ord (B ⟨ ↜≔ A ⟩)) ] (tm_strat A (tm_ord A)), (tm_strat B (tm_ord (B ⟨ ↜≔ A ⟩)))
  | Π[ LF_Kind, LF_Kind ] A , B => Π[ SF_Kind (tm_ord A), SF_Kind n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π[ LF_Kind, LF_Type ] A , B => Π[ SF_Kind (tm_ord A), SF_Type n          ] (tm_strat A (tm_ord A)), (tm_strat B n)
 end
with tm_strat (H : Tm LF) (n : nat) : Tm SF :=
  match H with
  | ρ M    => ρ (tm_strat M n)
  | σ H    => σ (tm_strat H n)
  | β M    => β (tm_strat M n)
  | ι M    => ι (tm_strat M n)
  | H ． G => (tm_strat H n) ． (tm_strat G n)
  | H ∙≡ G => (tm_strat H n) ∙≡ (tm_strat G n)
  | λ≡[ LF_Type, LF_Kind ] A , B => λ≡[ SF_Type (tm_ord A), SF_Kind n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | λ≡[ LF_Type, LF_Type ] A , B => λ≡[ SF_Type (tm_ord A), SF_Type (tm_ord B) ] (tm_strat A (tm_ord A)), (tm_strat B (tm_ord B))
  | λ≡[ LF_Kind, LF_Kind ] A , B => λ≡[ SF_Kind (tm_ord A), SF_Kind n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | λ≡[ LF_Kind, LF_Type ] A , B => λ≡[ SF_Kind (tm_ord A), SF_Type n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π≡[ LF_Type, LF_Kind ] A , B => Π≡[ SF_Type (tm_ord A), SF_Kind n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π≡[ LF_Type, LF_Type ] A , B => Π≡[ SF_Type (tm_ord A), SF_Type (tm_ord B) ] (tm_strat A (tm_ord A)), (tm_strat B (tm_ord B))
  | Π≡[ LF_Kind, LF_Kind ] A , B => Π≡[ SF_Kind (tm_ord A), SF_Kind n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  | Π≡[ LF_Kind, LF_Type ] A , B => Π≡[ SF_Kind (tm_ord A), SF_Type n           ] (tm_strat A (tm_ord A)), (tm_strat B n)
  end.

Fixpoint tm_collapse (M : Tm SF) : Tm LF :=
  match M with
  | ` (SF_Type _) => ` LF_Type
  | ` (SF_Kind _) => ` LF_Kind
  | ♭ n       => ♭ n
  | x ^^ A    => x ^^ (tm_collapse A)
  | M ∙ N     => (tm_collapse M) ∙ (tm_collapse N)
  | M ‼ H     => (tm_collapse M) ‼ (tm_collapse H)
  | λ[ SF_Type _, SF_Kind _ ] A , B => λ[ LF_Type, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | λ[ SF_Type _, SF_Type _ ] A , B => λ[ LF_Type, LF_Type ] (tm_collapse A), (tm_collapse B)
  | λ[ SF_Kind _, SF_Kind _ ] A , B => λ[ LF_Kind, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | λ[ SF_Kind _, SF_Type _ ] A , B => λ[ LF_Kind, LF_Type ] (tm_collapse A), (tm_collapse B)
  | Π[ SF_Type _, SF_Kind _ ] A , B => Π[ LF_Type, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | Π[ SF_Type _, SF_Type _ ] A , B => Π[ LF_Type, LF_Type ] (tm_collapse A), (tm_collapse B)
  | Π[ SF_Kind _, SF_Kind _ ] A , B => Π[ LF_Kind, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | Π[ SF_Kind _, SF_Type _ ] A , B => Π[ LF_Kind, LF_Type ] (tm_collapse A), (tm_collapse B)
 end
with tm_collapse (H : Tm SF) : Tm LF :=
  match H with
  | ρ M    => ρ (tm_collapse M)
  | σ H    => σ (tm_collapse H)
  | β M    => β (tm_collapse M)
  | ι M    => ι (tm_collapse M)
  | H ． G => (tm_collapse H) ． (tm_collapse G)
  | H ∙≡ G => (tm_collapse H) ∙≡ (tm_collapse G)
  | λ≡[ SF_Type _, SF_Kind _ ] A , B => λ≡[ LF_Type, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | λ≡[ SF_Type _, SF_Type _ ] A , B => λ≡[ LF_Type, LF_Type ] (tm_collapse A), (tm_collapse B)
  | λ≡[ SF_Kind _, SF_Kind _ ] A , B => λ≡[ LF_Kind, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | λ≡[ SF_Kind _, SF_Type _ ] A , B => λ≡[ LF_Kind, LF_Type ] (tm_collapse A), (tm_collapse B)
  | Π≡[ SF_Type _, SF_Kind _ ] A , B => Π≡[ LF_Type, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | Π≡[ SF_Type _, SF_Type _ ] A , B => Π≡[ LF_Type, LF_Type ] (tm_collapse A), (tm_collapse B)
  | Π≡[ SF_Kind _, SF_Kind _ ] A , B => Π≡[ LF_Kind, LF_Kind ] (tm_collapse A), (tm_collapse B)
  | Π≡[ SF_Kind _, SF_Type _ ] A , B => Π≡[ LF_Kind, LF_Type ] (tm_collapse A), (tm_collapse B)
  end.

Fixpoint tm_lift (M : Tm SF) (n : nat) : Tm SF :=
  match M with
  | ` (SF_Type m) => ` (SF_Type (m + n))
  | ` (SF_Kind m) => ` (SF_Kind (m + n))
  | ♭ n       => ♭ n
  | x ^^ A    => x ^^ (tm_lift A n)
  | M ∙ N     => (tm_lift M n) ∙ (tm_lift N n)
  | M ‼ H     => (tm_lift M n) ‼ (tm_lift H n)
  | λ[ SF_Type m, SF_Kind o ] A , B => λ[ SF_Type (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ[ SF_Type m, SF_Type o ] A , B => λ[ SF_Type (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ[ SF_Kind m, SF_Kind o ] A , B => λ[ SF_Kind (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ[ SF_Kind m, SF_Type o ] A , B => λ[ SF_Kind (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π[ SF_Type m, SF_Kind o ] A , B => Π[ SF_Type (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π[ SF_Type m, SF_Type o ] A , B => Π[ SF_Type (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π[ SF_Kind m, SF_Kind o ] A , B => Π[ SF_Kind (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π[ SF_Kind m, SF_Type o ] A , B => Π[ SF_Kind (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
 end
with tm_lift (H : Tm SF) (n : nat) : Tm SF :=
  match H with
  | ρ M    => ρ (tm_lift M n)
  | σ H    => σ (tm_lift H n)
  | β M    => β (tm_lift M n)
  | ι M    => ι (tm_lift M n)
  | H ． G => (tm_lift H n) ． (tm_lift G n)
  | H ∙≡ G => (tm_lift H n) ∙≡ (tm_lift G n)
  | λ≡[ SF_Type m, SF_Kind o ] A , B => λ≡[ SF_Type (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ≡[ SF_Type m, SF_Type o ] A , B => λ≡[ SF_Type (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ≡[ SF_Kind m, SF_Kind o ] A , B => λ≡[ SF_Kind (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | λ≡[ SF_Kind m, SF_Type o ] A , B => λ≡[ SF_Kind (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π≡[ SF_Type m, SF_Kind o ] A , B => Π≡[ SF_Type (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π≡[ SF_Type m, SF_Type o ] A , B => Π≡[ SF_Type (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π≡[ SF_Kind m, SF_Kind o ] A , B => Π≡[ SF_Kind (m + n), SF_Kind (o + n) ] (tm_lift A n), (tm_lift B n)
  | Π≡[ SF_Kind m, SF_Type o ] A , B => Π≡[ SF_Kind (m + n), SF_Type (o + n) ] (tm_lift A n), (tm_lift B n)
  end.

Lemma lift_open_comm : (∀ M n x A o, tm_lift  (M ⟨ n ↜ mk_fvar x A ⟩ ) o = (tm_lift  M o) ⟨ n ↜ mk_fvar x (tm_lift A o) ⟩) ∧
                       (∀ M n x A o, tm_lift (M ⟨ n ↜ mk_fvar x A ⟩ ) o = (tm_lift M o) ⟨ n ↜ mk_fvar x (tm_lift A o) ⟩).
  rewrite /open. apply tm_tm_mut_ind; crush.
  - destruct s; eauto.
  - case_eqp; eauto.
  - by destruct a0.
  - destruct b, s, s0; eauto.
  - destruct b, s, s0; eauto.
Qed.

Lemma lift_open_tm_comm : (∀ M n A o, tm_lift  (M ⟨ n ↜≔ A  ⟩ ) o = (tm_lift  M o) ⟨ n ↜≔  (tm_lift A o) ⟩) ∧
                          (∀ M n A o, tm_lift (M ⟨ n ↜≔= A ⟩ ) o = (tm_lift M o) ⟨ n ↜≔= (tm_lift A o) ⟩).
  rewrite /open. apply tm_tm_mut_ind; crush.
  - destruct s; eauto.
  - case_eqp; eauto.
  - by destruct a0.
  - destruct b, s, s0; eauto.
  - destruct b, s, s0; eauto.
Qed.

Lemma tm_tm_lift_ : (∀ M A, SF ⊢ M : A → ∀ n, SF ⊢ tm_lift M n : tm_lift A n) *
                     (∀ M A B, SF ⊢ M : A ≡ B → ∀ n, SF ⊢ tm_lift M n : tm_lift A n ≡ tm_lift B n).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - destruct s1, s2; econstructor; simplify using (@Ax SF); econstructor.
  - destruct s; econstructor; eauto.
  - destruct s1, s2; econstructor; try econstructor; eauto; intros; try inversion r; try lia; rewrite -(fst lift_open_comm); use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (fun x => tm_lift x n))); eauto.
  - destruct s1, s2; econstructor; eauto; intros; do 2 rewrite -(fst lift_open_comm); use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (fun x => tm_lift x n))); eauto.
  - destruct s1, s2; rewrite (fst lift_open_tm_comm); econstructor; eauto.
  - destruct s; econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - destruct s1, s2; rewrite (fst lift_open_tm_comm); econstructor; eauto.
  - destruct s; econstructor. exact: X. exact: X0. eauto.  exact: X. exact: X0. eauto.
  - destruct s, s'; econstructor; eauto; intros; rewrite -(fst lift_open_comm); rewrite -(snd lift_open_comm);
    have ->: (mk_fvar x (tm_lift A n) ‼ tm_lift H n) = tm_lift ((mk_fvar x A) ‼ H) n; eauto;
    rewrite -(fst lift_open_tm_comm);
    use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (fun x => tm_lift x n))); eauto.
  - destruct s, s'; econstructor; eauto; intros; rewrite -(fst lift_open_comm); rewrite -(snd lift_open_comm);
    have ->: (mk_fvar x (tm_lift A n) ‼ tm_lift H n) = tm_lift ((mk_fvar x A) ‼ H) n; eauto;
    rewrite -(fst lift_open_tm_comm);
    use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (fun x => tm_lift x n))); eauto.
  - econstructor; eauto.
Qed.


Lemma tm_tm_collapse_strat_inv : (∀ M, ∀ n, tm_collapse  (tm_strat  M n) = M) ∧
                                  (∀ M, ∀ n, tm_collapse (tm_strat M n) = M).
  apply tm_tm_mut_ind=> //=; intros; first [ destruct s; eauto | destruct a0 | destruct b, s, s0 | idtac ]; simpl in *; rewriter.
Qed.

Lemma collapse_open_comm : (∀ M n x A, tm_collapse  (M ⟨ n ↜ mk_fvar x A ⟩ ) = (tm_collapse  M) ⟨ n ↜ mk_fvar x (tm_collapse A) ⟩) ∧
                           (∀ M n x A, tm_collapse (M ⟨ n ↜ mk_fvar x A ⟩ ) = (tm_collapse M) ⟨ n ↜ mk_fvar x (tm_collapse A) ⟩).
  rewrite /open. apply tm_tm_mut_ind; crush.
  - destruct s; eauto.
  - case_eqp; eauto.
  - by destruct a0.
  - destruct b, s, s0; eauto.
  - destruct b, s, s0; eauto.
Qed.

Lemma collapse_open_tm_comm : (∀ M n A, tm_collapse  (M ⟨ n ↜≔ A ⟩ ) = (tm_collapse  M) ⟨ n ↜≔ (tm_collapse A) ⟩) ∧
                           (∀ M n A, tm_collapse (M ⟨ n ↜≔= A ⟩ ) = (tm_collapse M) ⟨ n ↜≔= (tm_collapse A) ⟩).
  rewrite /open. apply tm_tm_mut_ind; crush.
  - destruct s; eauto.
  - case_eqp; eauto.
  - by destruct a0.
  - destruct b, s, s0; eauto.
  - destruct b, s, s0; eauto.
Qed.

Lemma yyyy : (∀ M A,   SF ⊢ M : A     → LF ⊢ (tm_collapse M) : (tm_collapse A) ) *
             (∀ M A B, SF ⊢ M : A ≡ B → LF ⊢ (tm_collapse M) : (tm_collapse A) ≡ (tm_collapse B)).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - destruct s1, s2; econstructor; simplify using (@Ax SF); econstructor.
  - destruct s; econstructor; eauto.
  - destruct s1, s2; econstructor; try econstructor; eauto; intros; try inversion r; rewrite -(fst collapse_open_comm); use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (tm_collapse))); eauto.
  - destruct s1, s2; econstructor; eauto; intros; do 2 rewrite -(fst collapse_open_comm); use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (tm_collapse))); eauto.
  - destruct s1, s2; rewrite (fst collapse_open_tm_comm); econstructor; eauto.
  - destruct s; econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - destruct s1, s2; rewrite (fst collapse_open_tm_comm); econstructor; eauto.
  - destruct s; econstructor; eauto.
  - destruct s, s'; econstructor; eauto; intros; rewrite -(fst collapse_open_comm); rewrite -(snd collapse_open_comm);
    have ->: (mk_fvar x (tm_collapse A) ‼ tm_collapse H) = tm_collapse ((mk_fvar x A) ‼ H); eauto;
    rewrite -(fst collapse_open_tm_comm);
    use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (tm_collapse))); eauto.
  - destruct s, s'; econstructor; eauto; intros; rewrite -(fst collapse_open_comm); rewrite -(snd collapse_open_comm);
    have ->: (mk_fvar x (tm_collapse A) ‼ tm_collapse H) = tm_collapse ((mk_fvar x A) ‼ H); eauto;
    rewrite -(fst collapse_open_tm_comm);
    use_hypothesis; eapply (fin_not_in_map (fun x => annotated_box_map x (tm_collapse))); eauto.
  - econstructor; eauto.
Qed.

(*
Lemma strat_open_comm : (∀ M n x A, tm_strat  (M ⟨ n ↜ mk_fvar x A ⟩) (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩)) = (tm_strat  M (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩))) ⟨ n ↜ mk_fvar x (tm_strat A (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩))) ⟩) ∧
                        (∀ M n x A, tm_strat (M ⟨ n ↜ mk_fvar x A ⟩) (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩)) = (tm_strat M (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩))) ⟨ n ↜ mk_fvar x (tm_strat A (tm_ord (M ⟨ n ↜ mk_fvar x A ⟩))) ⟩).
  rewrite /open. apply tm_tm_mut_ind; obvious.
  - destruct s; eauto.
  - case_eqp; eauto.
  - by destruct a0.
  - move: (H n x A) (H0 n x A).
    bind ((tm_open (fvar_as_tm (Sorts:=LF)) n (mk_fvar x A) t)) as open_t.
    bind ((tm_open (fvar_as_tm (Sorts:=LF)) n (mk_fvar x A) p)) as open_p.
    move=> IH1 IH2.
    f_equal.


  - destruct b, s, s0.
    + simpl. move: (H n x A) (H0 n.+1 x A).
      bind ((tm_open (fvar_as_tm (Sorts:=LF)) n (mk_fvar x A) t)) as open_t.
      bind ((tm_open (fvar_as_tm (Sorts:=LF)) n.+1 (mk_fvar x A) t0)) as open_t0.
      move=> IH1 IH2. rewrite IH1. rewrite IH2.

  λ [SF_Type (tm_ord open_t), SF_Type (tm_ord open_t0)]
~ λ [SF_Type (tm_ord t), SF_Type (tm_ord t0)]

  tm_open (mk_fvar x (tm_strat A (tm_ord open_t))) (tm_strat t (tm_ord open_t))
~ tm_open (mk_fvar x (tm_strat A m))               (tm_strat t (tm_ord t))
      crw. crw.
  -
 eauto.
  - destruct b, s, s0; eauto.
Qed.
*)

Inductive tm_cmp : Tm LF → Tm SF → Prop :=
  | tm_cmp_type {n} : tm_cmp ` LF_Type ` (SF_Type n)
  | tm_cmp_kind {n} : tm_cmp ` LF_Kind ` (SF_Kind n)
  | tm_cmp_bvar {n} : tm_cmp (♭ n) (♭ n)
  | tm_cmp_fvar {x A B} : tm_cmp A B → tm_cmp (x ^^ A) (x ^^ B)
  | tm_cmp_app  {M M' N N'} : tm_cmp M M' → tm_cmp N N' → tm_cmp (M ∙ N) (M' ∙ N')
  | tm_cmp_cast {M M' N N'} : tm_cmp M M' → tm_cmp N N' → tm_cmp (M ‼ N) (M' ‼ N')
  | tm_cmp_lam_tk {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (λ[ LF_Type, LF_Kind ] A , B) (λ[ SF_Type m, SF_Kind n ] A', B')
  | tm_cmp_lam_tt {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (λ[ LF_Type, LF_Type ] A , B) (λ[ SF_Type m, SF_Type n ] A', B')
  | tm_cmp_lam_kk {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (λ[ LF_Kind, LF_Kind ] A , B) (λ[ SF_Kind m, SF_Kind n ] A', B')
  | tm_cmp_lam_kt {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (λ[ LF_Kind, LF_Type ] A , B) (λ[ SF_Kind m, SF_Type n ] A', B')
  | tm_cmp_pi_tk {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (Π[ LF_Type, LF_Kind ] A , B) (Π[ SF_Type m, SF_Kind n ] A', B')
  | tm_cmp_pi_tt {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (Π[ LF_Type, LF_Type ] A , B) (Π[ SF_Type m, SF_Type n ] A', B')
  | tm_cmp_pi_kk {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (Π[ LF_Kind, LF_Kind ] A , B) (Π[ SF_Kind m, SF_Kind n ] A', B')
  | tm_cmp_pi_kt {A A' B B' m n} : tm_cmp A A' → tm_cmp B B' → tm_cmp (Π[ LF_Kind, LF_Type ] A , B) (Π[ SF_Kind m, SF_Type n ] A', B')

with tm_cmp : Tm LF → Tm SF → Prop := .
(* (H : Tm SF) (G : Tm LF) : Prop :=
  match H, G with
  | ρ M, ρ N    => (tm_cmp M N)
  | σ H, σ G    => (tm_cmp H G)
  | β M, β N    => (tm_cmp M N)
  | ι M, ι N    => (tm_cmp M N)
  | H ． G , H' ． G' => (tm_cmp H H') ∧ (tm_cmp G G')
  | H ∙≡ G , H' ∙≡ G' => (tm_cmp H H') ∧ (tm_cmp G G')
  | (λ≡[ SF_Type _, SF_Kind _ ] A , B), (λ≡[ LF_Type, LF_Kind ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (λ≡[ SF_Type _, SF_Type _ ] A , B), (λ≡[ LF_Type, LF_Type ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (λ≡[ SF_Kind _, SF_Kind _ ] A , B), (λ≡[ LF_Kind, LF_Kind ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (λ≡[ SF_Kind _, SF_Type _ ] A , B), (λ≡[ LF_Kind, LF_Type ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (Π≡[ SF_Type _, SF_Kind _ ] A , B), (Π≡[ LF_Type, LF_Kind ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (Π≡[ SF_Type _, SF_Type _ ] A , B), (Π≡[ LF_Type, LF_Type ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (Π≡[ SF_Kind _, SF_Kind _ ] A , B), (Π≡[ LF_Kind, LF_Kind ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | (Π≡[ SF_Kind _, SF_Type _ ] A , B), (Π≡[ LF_Kind, LF_Type ] A', B') => (tm_cmp A A') ∧ (tm_cmp B B')
  | _, _ => False
  end.
*)

Lemma fooy : (∀ M n, tm_cmp  M (tm_strat  M n)) ∧
             (∀ M n, tm_cmp M (tm_strat M n)).
  apply tm_tm_mut_ind; intros; try econstructor; eauto.
  - destruct s; econstructor.
  - destruct a0; econstructor; eauto.
  - destruct b, s, s0; econstructor; eauto.
Admitted.

Record tm_comparable M A :=
  { B : Tm SF
  ; deriv : SF ⊢ (tm_strat M (tm_ord M)) : B
  ; compar : tm_cmp A B }.

Lemma zzzz : (∀ M A,   LF ⊢ M : A     → SF ⊢ (tm_strat  M (tm_ord M)) : tm_strat A (tm_ord M)) *
             (∀ M A B, LF ⊢ M : A ≡ B → SF ⊢ (tm_strat M (tm_ord M)) : (tm_strat A (tm_ord M)) ≡ (tm_strat B (tm_ord M))).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - admit.
  - admit.
  - admit.
  - destruct s1, s2.

Lemma zzzz : (∀ M A,   LF ⊢ M : A     → tm_comparable M A ) *
             (∀ M A B, LF ⊢ M : A ≡ B → SF ⊢ (tm_strat M (tm_ord M)) : (tm_strat A (tm_ord M)) ≡ (tm_strat B (tm_ord M))).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - admit.
  - admit.
  - destruct s1, s2. simplify using tm_comparable. econstructor. simpl. econstructor. econstructor.
    destruct B1. destruct s.

  - destruct s1; simplify using (@Ax LF); econstructor. econstructor; econstructor. econstructor.
  - simplify using tm_comparable. econstructor. simpl. econstructor.

Lemma zzzz : (∀ M A,   LF ⊢ M : A     → { n : nat & SF ⊢ (tm_strat M (tm_ord M))   : tm_lift (tm_strat A (tm_ord A)) n }) *
             (∀ M A B, LF ⊢ M : A ≡ B → SF ⊢ (tm_strat M (tm_ord M)) : (tm_strat A (tm_ord M)) ≡ (tm_strat B (tm_ord M))).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - admit. (* destruct s1, s2; econstructor; simplify using (@Ax LF); econstructor. *)
  - admit. (* destruct s; econstructor; eauto. *)
  - destruct s1, s2. exists (tm_ord B). simpl. econstructor. econstructor.
    Focus 2. intros.
    have: {n : nat & SF ⊢ tm_strat (B ⟨ ↜ mk_fvar x A ⟩) (tm_ord (B ⟨ ↜ mk_fvar x A ⟩)) : tm_lift ` (SF_Type 0) n}. admit.
    case. move=> n' H1.




 Search "deriv_tm_pi". Check (@SF_Rl_Type_Type ). Check (deriv_tm_pi (SF_Rl_Type_Type).


Lemma zzzz : (∀ M A,   LF ⊢ M : A     → { B : Tm SF & SF ⊢ (tm_strat M (tm_ord M)) : B }) *
             (∀ M A B, LF ⊢ M : A ≡ B → { A : Tm SF & { B : Tm SF & SF ⊢ (tm_strat M (tm_ord M)) : A ≡ B } }).
  apply deriv_tm_tm_mut_rect=> //=; intros.
  - destruct s1; simplify using (@Ax LF). econstructor. econstructor. econstructor.
  - simplify. destruct s.
    + remember d0 as H. clear HeqH. apply (fst yyyy) in H.  rewrite (fst tm_tm_collapse_strat_inv) in H.
      given (tm_collapse x0 = ` LF_Type) as H1 by admit.

    +

     apply (fst yyyy) in d0.  rewrite (fst tm_tm_collapse_strat_inv) in d0.
    exists (tm_strat A (tm_ord A)). econstructor.
    econstructor. econstructor.



(*
Lemma muhlemma : (∀ M x n, tm_ord (M ⟨ n ↜ x ⟩) = tm_ord M ∨ tm_ord (M ⟨ n ↜ x ⟩) = tm_ord x) ∧
                 (∀ M x n, tm_ord (M ⟨ n ↜ x ⟩) = 0 → False).
  split.
  - move=> M x n.
    bind ((fst muhlemma3) M x n) noeqn as H1.
    bind (fst muhlemma2 M (tm_ord M) x 0 n H1) noeqn as H2.
    given (tm_ord (M ⟨ n ↜ x ⟩) <= tm_ord (M ⟨ n ↜ x ⟩)) as H3.
    bind (fst muhlemma1 M (tm_ord (M ⟨ n ↜ x ⟩)) x 0 n H3) noeqn as H4.
    bind (fst muhlemma2 M (tm_ord (M ⟨ n ↜ x ⟩)) x 0 n H3) noeqn as H5.
    case: H5.
    left. lia. right.
    have: tm_ord (M ⟨ n ↜ x ⟩)
    case: H2.

    Focus 2.
    Search (_ <= maxn _ _).

*)

(*
Lemma not_top : (∀ M A, LF ⊢ M : A → tm_ord A <= tm_ord M) ∧
                (∀ M A B, LF ⊢ M : A ≡ B → maxn (tm_ord A) (tm_ord B) <= tm_ord M).
  apply deriv_tm_tm_mut_ind=> //=; intros.
  - destruct s1, s2. generate_fvar LF x A. inst.
    have: tm_ord B <= tm_ord M. eapply (fst muhlemma) with (m:=0).
    have: tm_ord (B ⟨ ↜ mk_fvar x A ⟩) <= 0 + tm_ord  M ∨ (tm_ord (B ⟨ ↜ mk_fvar x A ⟩)) <= 0 + tm_ord (mk_fvar x A).
    eapply muhlemma2. exact: H11.
    move=> [|]. move=> H'. exact: H'.
*)



Record PTSO_Jdg S := { jdg_tm : Tm S ; jdg_type : Tm S ; jdg_deriv : S ⊢ jdg_tm : jdg_type }.

Definition deriv_tm_to_deriv_tm_l1 {S : PTS.type} {H A B} (P : S ⊢ H : A ≡ B): Tm S := projT1 (fst (tm_typing P)).
Definition deriv_tm_to_deriv_tm_l2 {S : PTS.type} {H A B} (P : S ⊢ H : A ≡ B): S ⊢ A : (deriv_tm_to_deriv_tm_l1 P) := projT2 (fst (tm_typing P)).

Definition deriv_tm_to_deriv_tm_r1 {S : PTS.type} {H A B} (P : S ⊢ H : A ≡ B): Tm S := projT1 (snd (tm_typing P)).
Definition deriv_tm_to_deriv_tm_r2 {S : PTS.type} {H A B} (P : S ⊢ H : A ≡ B): S ⊢ B : (deriv_tm_to_deriv_tm_r1 P) := projT2 (snd (tm_typing P)).


Record PTSO_Morphism (S1 S2 : PTS.type) :=
  { ptsf_morphism_tm    : Tm S1 → Tm S2
  ; ptsf_morphism_deriv_tm  : ∀ {M A},   S1 ⊢ M : A     →                S2 ⊢ ptsf_morphism_tm M : ptsf_morphism_tm A
  ; ptsf_morphism_deriv_tm : ∀ {H A B}, S1 ⊢ H : A ≡ B → { G : Tm S2 & S2 ⊢ G : ptsf_morphism_tm A ≡ ptsf_morphism_tm B }
  }.

Arguments sort_map {S1} {S2}.
Arguments sort_map_preserves_ax {S1} {S2}.
Arguments sort_map_preserves_rl {S1} {S2}.

Section PTS_F_Morphism.
  Context {S1 S2 : PTS.type}.
  Variable (F : PTS_Morphism S1 S2).

  Fixpoint ptsf_map_tm (M : Tm S1): Tm S2 :=
    match M with
    | ` s    => ` (sort_map F s)
    | ♭ n    => ♭ n
    | X ^^ A => X ^^ (ptsf_map_tm A)
    | A ‼ H  => ptsf_map_tm A ‼ ptsf_map_tm H
    | A ∙ B  => ptsf_map_tm A ∙ ptsf_map_tm B
    | tm_binder b A B => tm_binder b (ptsf_map_tm A) (ptsf_map_tm B)
    end
  with ptsf_map_tm (H : Tm S1): Tm S2 :=
    match H with
    | ρ M => ρ (ptsf_map_tm M)
    | σ M => σ (ptsf_map_tm M)
    | M ．N => (ptsf_map_tm M) ．(ptsf_map_tm N)
    | β M => β (ptsf_map_tm M)
    | ι M => ι (ptsf_map_tm M)
    | M ∙≡ N => (ptsf_map_tm M) ∙≡ (ptsf_map_tm N)
    | tm_binder b M N => tm_binder b (ptsf_map_tm M) (ptsf_map_tm N)
    end.

  Notation ptsf_map := (fix ptsf_map_tm (M : Tm S1) : Tm S2 :=
              match M with
              | ` s => ` (sort_map F s)
              | ♭ n => ♭ n
              | X1 ^^ A0 => X1 ^^ (ptsf_map_tm A0)
              | A0 ‼ H => ptsf_map_tm A0 ‼ ptsf_map_tm H
              | A0 ∙ B0 => ptsf_map_tm A0 ∙ ptsf_map_tm B0
              | tm_binder b A0 B0 => tm_binder b (ptsf_map_tm A0) (ptsf_map_tm B0)
              end
            with ptsf_map_tm (H : Tm S1) : Tm S2 :=
              match H with
              | ρ M => ρ (ptsf_map_tm M)
              | σ M => σ (ptsf_map_tm M)
              | M ． N => ptsf_map_tm M ． ptsf_map_tm N
              | M ∙≡ N => ptsf_map_tm M ∙≡ ptsf_map_tm N
              | tm_binder b M N => tm_binder b (ptsf_map_tm M) (ptsf_map_tm N)
              | β M => β (ptsf_map_tm M)
              | ι M => ι (ptsf_map_tm M)
              end
            for
            ptsf_map_tm).

  Lemma map_open_comm : (∀ M n x A, ptsf_map_tm  (M ⟨ n ↜ mk_fvar x A ⟩ ) = (ptsf_map_tm  M) ⟨ n ↜ mk_fvar x (ptsf_map_tm A) ⟩) ∧
                        (∀ M n x A, ptsf_map_tm (M ⟨ n ↜ mk_fvar x A ⟩ ) = (ptsf_map_tm M) ⟨ n ↜ mk_fvar x (ptsf_map_tm A) ⟩).
    rewrite /open. apply tm_tm_mut_ind; crush.
    - case_eqp; eauto.
    - by destruct a0.
  Qed.

  Lemma foo : ∀ B x A C y s, S2 ⊢ ptsf_map_tm A : ` (sort_map F s) → mk_fvar x (ptsf_map_tm A) ∉ tm_hfv (ptsf_map_tm B) ∪ tm_hfv (ptsf_map_tm C)
                        → S2 ⊢ ptsf_map_tm (B ⟨ ↜ mk_fvar x A ⟩) : ptsf_map_tm (C ⟨ ↜ mk_fvar x A ⟩)
                        → S2 ⊢ (ptsf_map_tm B) ⟨ ↜ mk_fvar y (ptsf_map_tm A) ⟩ : (ptsf_map_tm C) ⟨ ↜ mk_fvar y (ptsf_map_tm A) ⟩.
    intros.
    do 2 revert_top.
    do 2 rewrite (fst map_open_comm).
    intros.
    bind (fst (tm_tm_deriv_open_implies_cofinite S2) ((ptsf_map_tm B)) ((ptsf_map_tm C))
                                                       x (ptsf_map_tm A) (sort_map F s) X H X0) as H'.
    simplify. apply d.
  Admitted.

  Lemma preserves_deriv : (∀ {M A},   S1 ⊢ M : A     → S2 ⊢ ptsf_map_tm M : ptsf_map_tm A) *
                          (∀ {H A B}, S1 ⊢ H : A ≡ B → S2 ⊢ ptsf_map_tm H : ptsf_map_tm A ≡ ptsf_map_tm B).
    apply deriv_tm_tm_mut_rect; intros.
    - econstructor. by apply sort_map_preserves_ax.
    - econstructor. eauto.
    - econstructor; eauto. by apply sort_map_preserves_rl.
      move=> v ?.
      bind (ptsf_map_tm A) as A'. bind (ptsf_map_tm B) as B'.
   (*
      generate_fvar S2 x (ptsf_map_tm A).
      generate_fvar S1 y A.
    *)
      have: S2 ⊢ ptsf_map_tm (B ⟨ ↜ mk_fvar v A ⟩) : ptsf_map_tm ` s2.
      use_hypothesis.
      eapply (fin_not_in_map (annotated_box_rebuild (ptsf_map A))).
      eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.

obvious.
      eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.

      have ->: ` (sort_map F s2) = ` (sort_map F s2) ⟨ ↜ mk_fvar v (ptsf_map A) ⟩. eauto.
      have ->: ` (sort_map F s2) = ptsf_map_tm ` s2. eauto.

      eapply (@foo B y A (` s2)) eauto. subst. eauto. subst. move/fin_in_union => [|]; move/(fst (tm_tm_fv_hfv_sub_fv_hafv _)) /fin_in_union => [|]; eauto.
      simpl in *.
      unfold ptsf_map_tm.
      move: foo. unfold ptsf_map_tm. move=> top.
      eapply foo.
      move: ((fst (typed_substitution _)) _ _ i0).


  ; ptsf_morphism_deriv_tm  : ∀ {M A},   S1 ⊢ M : A     →                S2 ⊢ ptsf_morphism_tm M : ptsf_morphism_tm A
  ; ptsf_morphism_deriv_tm : ∀ {H A B}, S1 ⊢ H : A ≡ B → { G : Tm S2 & S2 ⊢ G : ptsf_morphism_tm A ≡ ptsf_morphism_tm B }

End PTS_F_Morphism.

Inductive LF := LF_Type | LF_Kind.
Inductive LF_Ax : LF → LF → Prop := | LF_Ax_Type_Kind : LF_Ax LF_Type LF_Kind.
Inductive LF_Rl : LF → LF → Prop := | LF_Rl_Type_Type : LF_Rl LF_Type LF_Type | LF_Rl_Type_Kind : LF_Rl LF_Type LF_Kind.

Definition LF_eq (x y : LF): bool :=
  match x, y with
  | LF_Type, LF_Type => true
  | LF_Kind, LF_Kind => true
  | _, _ => false
  end.

Lemma LF_eqP : Equality.axiom LF_eq.
  case=> [] [] /=; econstructor; done.
Qed.

HB.instance Definition _ := hasDecEq.Build LF LF_eqP.
HB.instance Definition _ := isPTS.Build LF LF_Ax LF_Rl.


Inductive SLF := SLF_Type of nat | SLF_Kind of nat.
Inductive SLF_Ax : SLF → SLF → Prop := | SLF_Ax_Type_Kind {n} : SLF_Ax (SLF_Type n) (SLF_Kind n).
Inductive SLF_Rl : SLF → SLF → Prop :=
  | SLF_Rl_Type_Type {n m} : m <= n → SLF_Rl (SLF_Type n) (SLF_Type m)
  | SLF_Rl_Type_Kind {n m} : m < n → SLF_Rl (SLF_Type n) (SLF_Kind m).

Definition SLF_eq (x y : SLF): bool :=
  match x, y with
  | SLF_Type n, SLF_Type m => n == m
  | SLF_Kind n, SLF_Kind m => n == m
  | _, _ => false
  end.

Lemma SLF_eqP : Equality.axiom SLF_eq.
  case=> n [] m /=; by [ right | apply: (iffP eqP) => [-> | [ -> ]] ].
Qed.

HB.instance Definition _ := hasDecEq.Build SLF SLF_eqP.
HB.instance Definition _ := isPTS.Build SLF SLF_Ax SLF_Rl.


Lemma collapse_map : (∀ {M A}, SLF ⊢ M : A → Tm LF) * (∀ {M A B}, SLF ⊢ M : A ≡ B → Tm LF).
  apply deriv_tm_tm_mut_rect; intros.
  - exact: (` LF_Type).
  - exact: (x ^^ X).
  - generate_fvar SLF v A.  inst.
    exact: (Π X, i0 ⟨ ↝ mk_fvar v X ⟩).
  - generate_fvar SLF v A. inst.
    exact: (λ X0, i0 ⟨ ↝ mk_fvar v X0 ⟩).
  - exact: (X ∙ X0).
  - exact: (X0 ‼ X1).
  - exact: (ρ X).
  - exact: (ρ X).


Definition PTSO_map (S1 S2 : PTS.type) := PTSO_Jdg S1 → PTSO_Jdg S2.
Definition PTSO_morphism {S1 S2 : PTS.type} (f : PTSO_map S1 S2) :=
  ∀ (M N : PTSO_Jdg S1), S1 ⊢ jdg_tm M = jdg_tm N → S2 ⊢ jdg_tm (f M) = jdg_tm (f N).


(*
Notation          "'ℵ_' x : A , P" := (Cofinite (annotated_box_unfinite A) (fun x => P)) (at level 200, x name, A at level 200, right associativity) : PTSO_scope.
Reserved Notation "⊢ t : T"     (at level 80, t, T at level 30, no associativity).
Reserved Notation "⊢ H : M ≡ N" (at level 80, H, M, N at level 30, no associativity).

(******************** *** ********************)
(******************** RAW ********************)
(******************** *** ********************)

Inductive deriv_tm : Tm → Tm → Prop :=
  | deriv_tm_sort_ {s1 s2} : Ax s1 s2 → ⊢ ` s1 : ` s2
  | deriv_tm_fvar_ {x A s} : ⊢ A : ` s → ⊢ x ^^ A : A
  | deriv_tm_pi_   {A B s1 s2} : Rl s1 s2 → ⊢ A : ` s1
                              → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ B ⟨ ↜ mk_fvar x A ⟩ : ` s2)
                              → ⊢ Π A, B : ` s2
  | deriv_tm_lam_  {A B s M}  : ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ M ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩)
                             → ⊢ Π A, B : ` s
                             → ⊢ λ A, M : Π A, B
  | deriv_tm_app_ {A B M N} : ⊢ M : Π A, B → ⊢ N : A → ⊢ M ∙ N : B ⟨ ↜≔ N ⟩
  | deriv_tm_cast_ {A B M H s} : ⊢ M : A → ⊢ B : ` s → ⊢ H : A ≡ B → ⊢ M ‼ H : B

where "⊢ M : A" := (deriv_tm M A) : PTSO_scope

with deriv_tm : Tm → Tm → Tm → Prop :=
  | deriv_tm_refl_ {A B} : ⊢ A : B →  ⊢ ρ A : A ≡ A
  | deriv_tm_symm_ {H A B} : ⊢ H : A ≡ B → ⊢ σ H : B ≡ A
  | deriv_tm_tran_ {H G A B C} : ⊢ H : A ≡ B → ⊢ G : B ≡ C → ⊢ H ．G : A ≡ C
  | deriv_tm_beta_ {M N A B} : ⊢ (λ A, M) ∙ N : B → ⊢ β ((λ A, M) ∙ N) : ((λ A, M) ∙ N) ≡ M ⟨ ↜≔ N ⟩
  | deriv_tm_iota_ {M A B s H} : ⊢ M : A → ⊢ B : ` s → ⊢ H : A ≡ B → ⊢ ι (M ‼ H) : M ≡ M ‼ H
  | deriv_tm_pi_ {A A' B B' s s' H G} : ⊢ Π A, B : ` s → ⊢ Π A', B' : ` s'
                                       → ⊢ H : A ≡ A' → ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩ ≡ B' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                       → ⊢ (Π≡ H, G) : (Π A , B) ≡ (Π A' , B')
  | deriv_tm_lam_ {A A' M M' B B' H G} : ⊢ λ A, M : B → ⊢ λ A', M' : B'
                                      → ⊢ H : A ≡ A' →  ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : M ⟨ ↜ mk_fvar x A ⟩ ≡ M' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                      → ⊢ (λ≡ H, G) : (λ A , M) ≡ (λ A' , M')
   | deriv_tm_app_ {M M' N N' B B' H G} : ⊢ M ∙ N : B → ⊢ M' ∙ N' : B'
                                        → ⊢ H : M ≡ M' → ⊢ G : N ≡ N'
                                        → ⊢ H ∙≡ G : (M ∙ N) ≡ (M' ∙ N')
where "⊢ H : M ≡ N" := (deriv_tm H M N) : PTSO_scope.

(**************************************** ***** ****************************************)
(**************************************** RULES ****************************************)
(**************************************** ***** ****************************************)

Definition deriv_tm_sort {s1 s2} :     Ax s1 s2
                                (*------------------- sort axiom *)
                                →   ⊢ ` s1 : ` s2.
econstructor; eauto. Qed.

Definition deriv_tm_fvar {x A s} :    ⊢ A : ` s
                                (*------------------- free var *)
                                →   ⊢ x ^^ A : A.
econstructor; eauto. Qed.

Definition deriv_tm_pi {A B s1 s2} : Rl s1 s2
                                  →    ⊢ A : ` s1 →     (ℵ_ x : A, ⊢ B ⟨ ↜ x ⟩ : ` s2)
                                  (*------------------------------------------------------ prod formation *)
                                  →            ⊢ Π A, B : ` s2.
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_lam {A B s M} :   (ℵ_ x : A, ⊢ M ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩) →     ⊢ Π A, B : ` s
                                 (*----------------------------------------------------------------- prod intro *)
                                 →                       ⊢ λ A, M : Π A, B.
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_app {A B M N} :    ⊢ M : Π A, B →      ⊢ N : A
                                 (*------------------------------------ prod elim *)
                                 →       ⊢ M ∙ N : B ⟨ ↜≔ N ⟩.
econstructor; eauto. Qed.

Definition deriv_tm_cast {A B M H s} : ⊢ M : A →     ⊢ B : ` s →     ⊢ H : A ≡ B
                                    (*-------------------------------------------- explicit conversion *)
                                    →              ⊢ M ‼ H : B.
econstructor; eauto. Qed.

Definition deriv_tm_refl {A B} :    ⊢ A : B
                               (*------------------ reflexive *)
                               →  ⊢ ρ A : A ≡ A.
econstructor; eauto. Qed.

Definition deriv_tm_symm {H A B} :   ⊢ H : A ≡ B
                                 (*------------------ symmetric *)
                                 →  ⊢ σ H : B ≡ A.
econstructor; eauto. Qed.

Definition deriv_tm_tran {H G A B C} :  ⊢ H : A ≡ B →    ⊢ G : B ≡ C
                                     (*----------------------------------- transitive *)
                                     →        ⊢ H ．G : A ≡ C.
econstructor; eauto. Qed.

Definition deriv_tm_beta {M N A B} :               ⊢ (λ A, M) ∙ N : B
                                   (*-------------------------------------------------------- beta reduction *)
                                   →   ⊢ β ((λ A, M) ∙ N) : ((λ A, M) ∙ N) ≡ M ⟨ ↜≔ N ⟩.
econstructor; eauto. Qed.

Definition deriv_tm_iota {M A B s H} :   ⊢ M : A →      ⊢ B : ` s →      ⊢ H : A ≡ B
                                     (*--------------------------------------------------- iota reduction *)
                                     →           ⊢ ι (M ‼ H) : M ≡ M ‼ H.
econstructor; eauto. Qed.

Definition deriv_tm_pi {A A' B B' s s' H G} :      ⊢ Π A, B : ` s →                ⊢ Π A', B' : ` s'
                                            →      ⊢ H : A ≡ A'   →     (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩ ≡ B' ⟨ ↜≔ x ‼ H ⟩)
                                            (*-------------------------------------------------------------------------------- prod equiv. *)
                                            →                 ⊢ (Π≡ H, G) : (Π A , B) ≡ (Π A' , B').
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_lam {A A' M M' B B' H G} :     ⊢ λ A, M : B →                ⊢ λ A', M' : B'
                                             →     ⊢ H : A ≡ A' →     (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : M ⟨ ↜ x ⟩ ≡ M' ⟨ ↜≔ x ‼ H ⟩)
                                             (*--------------------------------------------------------------------------- abs equiv. *)
                                             →              ⊢ (λ≡ H, G) : (λ A , M) ≡ (λ A' , M').
unfold Cofinite=> *; simplify; econstructor; eauto. Qed.

Definition deriv_tm_app {M M' N N' B B' H G} :      ⊢ M ∙ N : B  →       ⊢ M' ∙ N' : B'
                                             →      ⊢ H : M ≡ M' →       ⊢ G : N ≡ N'
                                             (*------------------------------------------------- app equiv.*)
                                             →         ⊢ H ∙≡ G : (M ∙ N) ≡ (M' ∙ N').
econstructor; eauto. Qed.


Definition deriv_cnstr :=
  (@deriv_tm_sort, @deriv_tm_fvar, @deriv_tm_pi, @deriv_tm_lam, @deriv_tm_app, @deriv_tm_cast,
   @deriv_tm_refl, @deriv_tm_symm, @deriv_tm_tran, @deriv_tm_beta, @deriv_tm_iota, @deriv_tm_pi, @deriv_tm_lam, @deriv_tm_app).

Hint Resolve deriv_tm_sort deriv_tm_fvar deriv_tm_pi deriv_tm_lam deriv_tm_app deriv_tm_cast
   deriv_tm_refl deriv_tm_symm deriv_tm_tran deriv_tm_beta deriv_tm_iota deriv_tm_pi deriv_tm_lam deriv_tm_app : core.

Scheme deriv_tm_mut_ind   := Induction for deriv_tm  Sort Prop
  with deriv_tm_mut_ind  := Induction for deriv_tm Sort Prop.

Combined Scheme deriv_tm_tm_mut_ind from deriv_tm_mut_ind, deriv_tm_mut_ind.


(**************************************************************************************************)
(**************************************************************************************************)
(******************************************** THEOREMS ********************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Notation semitype A := ((∃ s, A = ` s) ∨ (∃ s, ⊢ A : ` s)).
Notation    typed  A := (∃ B, ⊢ A : B).
Notation    proves H := (∃ A B, ⊢ H : A ≡ B).
Notation  is_type A := (∃ B, ⊢ B : A).
Notation "⊢ M = N"     := (∃ H, ⊢ H : M ≡ N)  (at level 80, M, N at level 30, no associativity).
Notation "⊢ A : B : C" := (⊢ A : B ∧ ⊢ B : C) (at level 80, A, B, C at level 30, no associativity).


Theorem tm_tm_deriv_implies_local_closedness : (∀ M A  , ⊢ M : A     → 0 ≻ M) ∧
                                                (∀ H A B, ⊢ H : A ≡ B → 0 ≻ H).
  apply deriv_tm_tm_mut_ind=> /= *; apply lc_implies_local_closedness; immediate; intuition; apply local_closedness_implies_lc;
  first [ eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box
        | reverts; repeat (
                match goal with
                | [ |- ?n ≻ ?X -> _ ] => (move/(fst tm_tm_local_closednessP) => /= ? || move/(snd tm_tm_local_closednessP) => /= ?)
                | [ |- ?n ≻ ?X ] => (apply/(fst tm_tm_local_closednessP) || apply/(snd tm_tm_local_closednessP)); simpl
                | [ |- ?n -> _ ] => intro
                end); lia ].
Qed.

Definition  tm_deriv_implies_local_closedness := fst tm_tm_deriv_implies_local_closedness.
Definition tm_deriv_implies_local_closedness := snd tm_tm_deriv_implies_local_closedness.

Local Hint Resolve tm_deriv_implies_local_closedness tm_deriv_implies_local_closedness : core.


Theorem typed_hsubstitution : (∀ M A,    ⊢ M : A      → ∀ N B, ⊢ N : B → ∀ x, ⊢ M [h| mk_fvar x B ≔ N  ] : A [h| mk_fvar x B ≔ N ]) ∧
                              (∀ H A A', ⊢ H : A ≡ A' → ∀ N B, ⊢ N : B → ∀ x, ⊢ H [h| mk_fvar x B ≔= N ] : A [h| mk_fvar x B ≔ N ] ≡ A' [h| mk_fvar x B ≔ N ]).
Proof using Type with eauto.
  apply deriv_tm_tm_mut_ind=> //=; intros; eauto;
  first (open_solve; simplify; rewrite (fst not_hfv_implies_idempotent_hsubst); eauto);
    try (rewrite (fst tm_tm_open_tm_hsubst_is_hsubst_open_tm); eauto);
    eapply deriv_cnstr; eauto; econstructor=> y *.

  - rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious.
  - rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)... rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious.

  - enough ((mk_fvar y (A [h| mk_fvar x B0 ≔ N])) ‼ H [h| mk_fvar x B0 ≔= N] = ((mk_fvar y A) ‼ H) [h| mk_fvar x B0 ≔ N]). rw.
    rewrite -(snd tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_tm_hsubst_is_hsubst_open_tm)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious. given (y ≠ x) by obvious. open_solve. obvious.
  - enough ((mk_fvar y (A [h| mk_fvar x B0 ≔ N])) ‼ H [h| mk_fvar x B0 ≔= N] = ((mk_fvar y A) ‼ H) [h| mk_fvar x B0 ≔ N]). rw.
    rewrite -(snd tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_hsubst_is_hsubst_open)...
    rewrite -(fst tm_tm_open_tm_hsubst_is_hsubst_open_tm)...
    use_hypothesis... eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _]))); obvious.
    obvious. obvious. given (y ≠ x) by obvious. open_solve. obvious.

  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Qed.


Lemma tm_unique : ∀ H A B, ⊢ H : A ≡ B → ∀ C D, ⊢ H : C ≡ D → A = C ∧ B = D.
  move=> H A B. elim; obvious iter 1 using deriv_tm; try (generate_fvar x A0); inst; do 2? (simplify; subst); immediate; inst;
      first [ given (B0 ⟨ ↜ mk_fvar x A1 ⟩ = B1 ⟨ ↜ mk_fvar x A1 ⟩ ∧ B' ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩ = B'0 ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩) => [[]]
          | given (M ⟨ ↜ mk_fvar x A1 ⟩ = M0 ⟨ ↜ mk_fvar x A1 ⟩ ∧ M' ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩ = M'0 ⟨ ↜≔ mk_fvar x A1 ‼ H1 ⟩) => [[]]].
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. eapply tm_tm_open_inj. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto. eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. use_hypothesis. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. eapply tm_tm_open_inj. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto. eauto.
    move=> Q. move/(fst tm_tm_open_tm_cast_inj)=> R. f_equal. use_hypothesis. apply tm_tm_in_fv_implies_freshness; eauto. apply tm_tm_in_fv_implies_freshness; eauto.
Qed.


Theorem typed_substitution : (∀ M A,    ⊢ M : A      → ∀ N B, ⊢ N : B → ∀ x, mk_fvar x B ∉ tm_hafv M → mk_fvar x B ∉ tm_hafv A  → ⊢ M [ mk_fvar x B ≔ N  ] : A [ mk_fvar x B ≔ N  ]) ∧
                             (∀ H A A', ⊢ H : A ≡ A' → ∀ N B, ⊢ N : B → ∀ x, mk_fvar x B ∉ tm_hafv H → mk_fvar x B ∉ tm_hafv A → mk_fvar x B ∉ tm_hafv A' → ⊢ H [ mk_fvar x B ≔= N ] : A [ mk_fvar x B ≔ N  ] ≡ A' [ mk_fvar x B ≔ N ]).
  split; move=> *.
  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). apply typed_hsubstitution; eauto.
  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). rewrite -(snd tm_tm_hsubst_as_subst); eauto. apply typed_hsubstitution; eauto.
Qed.

(* → ∀ x, mk_fvar x B ∉ tm_hafv M → mk_fvar x B ∉ tm_hafv A  *)
(* ∀ x, mk_fvar x B ∉ tm_hafv H → mk_fvar x B ∉ tm_hafv A → mk_fvar x B ∉ tm_hafv A' → *)
(*Lemma typed_fvar_generalization x y B : (∀ M A,     ⊢ M [ mk_fvar x B ≔  mk_fvar y B ] : A [ mk_fvar x B ≔ mk_fvar y B ] → ⊢ M : A ) ∧
                                        (∀ H A A',  ⊢ H [ mk_fvar x B ≔= mk_fvar y B ] : A [ mk_fvar x B ≔ mk_fvar y B ] ≡ A' [ mk_fvar x B ≔ mk_fvar y B ] → ⊢ H : A ≡ A').
  apply tm_tm_mut_ind=> //=; intros; eauto.
  -
  split; move=> *.

  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). apply typed_hsubstitution; eauto.
  - do 2 (rewrite -(fst tm_tm_hsubst_as_subst); eauto). rewrite -(snd tm_tm_hsubst_as_subst); eauto. apply typed_hsubstitution; eauto.
Qed.*)


Lemma typed_open_implies_typed_open_subst : (∀ M A B x, ⊢ M ⟨ ↜ mk_fvar x B ⟩ : A ⟨ ↜ mk_fvar x B ⟩
                                                       → ∀ N, ⊢ N : B → mk_fvar x B ∉ tm_hafv M → mk_fvar x B ∉ tm_hafv A
                                                       → ⊢ M ⟨  ↜ mk_fvar x B ≔ N ⟩ : A ⟨  ↜ mk_fvar x B ≔ N ⟩).
  intros. apply typed_substitution; eauto; by apply tm_tm_hafv_ignores_open.
Qed.

Lemma tm_typing : ∀ H A B, ⊢ H : A ≡ B -> typed A ∧ typed B.
  move=> H A B. elim; obvious. inversion H0; subst. inversion H3; subst.
  generate_fvar x A1.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar x A1)); try (apply tm_tm_in_fv_implies_freshness; eauto).
  inst. inversion H8; subst.
  econstructor.
  eapply typed_open_implies_typed_open_subst; eauto.
Qed.

Lemma typed_cofinite_open_implies_open_tm : (∀ M N A B, (ℵ_ x : B, ⊢ M ⟨ ↜ x ⟩ : A ⟨ ↜ x ⟩) → ⊢ N : B → ⊢ M ⟨  ↜≔ N ⟩ : A ⟨  ↜≔ N ⟩).
  intros. destruct H.
  generate_fvar v B.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar v B)).
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar v B)).
  inst. apply typed_open_implies_typed_open_subst; eauto.
  apply tm_tm_in_fv_implies_freshness; eauto.
  apply tm_tm_in_fv_implies_freshness; eauto.
Qed.

Theorem type_correct : (∀ M A, ⊢ M : A → semitype A).
  apply deriv_tm_ind; obvious.
  - inversion H0; subst.
    right. exists x0. given (∀ N, ` x0 = ` x0 ⟨ ↜≔ N ⟩) => Q.
    rewrite (Q N).
    apply typed_cofinite_open_implies_open_tm with (B:=` x). econstructor. apply H7. eauto.
  - inversion H2; subst.
    right. exists x0. given (∀ N, ` x0 = ` x0 ⟨ ↜≔ N ⟩) => Q.
    rewrite (Q N).
    apply typed_cofinite_open_implies_open_tm with (B:=A). econstructor. apply H8. eauto.
Qed.


Lemma tm_tm_deriv_open_implies_cofinite : (∀ M B    x A s, ⊢ A : ` s → mk_fvar x A ∉ tm_hfv M ∪ tm_hfv B → ⊢ M ⟨ ↜ mk_fvar x A ⟩ : B ⟨ ↜ mk_fvar x A ⟩ → (ℵ_ x : A, ⊢ M ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩)) ∧
                                           (∀ G M M' H x A s, ⊢ A : ` s → mk_fvar x A ∉ tm_hfv G ∪ tm_hfv H ∪ tm_hfv M ∪ tm_hfv M' → ⊢ G ⟨ ↜ mk_fvar x A ⟩ : M ⟨ ↜ mk_fvar x A ⟩ ≡ M' ⟨ ↜≔ mk_fvar x A ‼ H ⟩ → (ℵ_ x : A, ⊢ G ⟨ ↜ x ⟩ : M ⟨ ↜ x ⟩ ≡ M' ⟨ ↜≔ x ‼ H ⟩)).
  split.

  move=> M B x A H1 H2 H3. econstructor=> y H4.
  have: ⊢ M ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A  ]  : B ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A ].
    apply typed_substitution; eauto. econstructor; eauto. apply tm_tm_hafv_ignores_open; eauto.  move/(fst tm_tm_hafv_sub_hfv); eauto. apply tm_tm_hafv_ignores_open; move/(fst tm_tm_hafv_sub_hfv); eauto.
  do 2 rewrite (fst tm_tm_rename_is_subst_fvar).
  bind (fst tm_tm_deriv_implies_local_closedness _ _ H) noeqn as H5.
  given (0 ≻ B ⟨ ↜ mk_fvar x A ⟩) as H6 by (eapply (fst tm_tm_deriv_type_implies_local_closedness); eauto).
  rewrite (rename_unfold _ _ H5).
  rewrite (rename_unfold _ _ H6).
  do 2 rewrite -open_double_perm.
  case_eqp on x y.
  - do 2 rewrite close_open_is_open. do 2 rewrite open_idempotent. done.
  - given ((mk_fvar x A) ≠ (mk_fvar y A)) as E' by (case; eauto).
    given (0 ≻ M ⟨ ↜ mk_fvar y A ⟩) as H7 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ B ⟨ ↜ mk_fvar y A ⟩) as H8 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    rewrite -(rename_unfold _ _ H7).
    rewrite -(rename_unfold _ _ H8).
    do 2 rewrite -(fst tm_tm_rename_is_subst_fvar).
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.

  move=> G M M' H x A s H1 H2 H3. econstructor=> y H4. repeat split_not_in_union.
  rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar y A)). rewrite (fst tm_tm_open_tm_is_open_subst _ _ (mk_fvar y A)) in H3.
  have: ⊢ G ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔= mk_fvar y A  ]  : M ⟨ ↜ mk_fvar x A ⟩ [ mk_fvar x A ≔ mk_fvar y A ] ≡ M' ⟨  ↜ mk_fvar y A ⟩ [ mk_fvar y A ≔ mk_fvar x A ‼ H ] [ mk_fvar x A ≔ mk_fvar y A ].
    apply typed_substitution; eauto. econstructor; eauto. apply tm_tm_hafv_ignores_open; eauto. move/(snd tm_tm_hafv_sub_hfv); eauto. apply tm_tm_hafv_ignores_open; move/(fst tm_tm_hafv_sub_hfv); eauto. admit.
  rewrite (snd tm_tm_rename_is_subst_fvar).
  do 2 rewrite (fst tm_tm_rename_is_subst_fvar).
  bind (tm_deriv_implies_local_closedness H3) noeqn as Q1.
  given (0 ≻ M  ⟨ ↜ mk_fvar x A ⟩) as Q2 by (eapply (snd tm_tm_deriv_type_implies_local_closedness); eauto).
  given (0 ≻ M' ⟨  ↜ mk_fvar y A ≔ mk_fvar x A ‼ H ⟩) as Q3 by (eapply (snd tm_tm_deriv_type_implies_local_closedness); eauto).
  rewrite (rename_unfold _ _ Q1). rewrite (rename_unfold _ _ Q2). rewrite (rename_unfold _ _ Q3).
  do 2 rewrite -open_double_perm.
  case_eqp on x y.
  - do 3 rewrite close_open_is_open. do 2 rewrite open_idempotent. admit.
  - given ((mk_fvar x A) ≠ (mk_fvar y A)) as E' by (case; eauto).
    given (0 ≻ G ⟨ ↜ mk_fvar y A ⟩) as Q4 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ M ⟨ ↜ mk_fvar y A ⟩) as Q5 by (apply local_closedness_decremented_by_open, (local_closedness_incremented_by_open 0 (mk_fvar x A)); eauto).
    given (0 ≻ M' ⟨  ↜ mk_fvar y A ≔ mk_fvar x A ‼ H ⟩) as Q6 by admit.
    rewrite -(rename_unfold _ _ Q4). rewrite -(rename_unfold _ _ Q5). rewrite -(rename_unfold _ _ Q6).
    rewrite -(snd tm_tm_rename_is_subst_fvar). do 2 rewrite -(fst tm_tm_rename_is_subst_fvar).
    rewrite (snd is_fresh_implies_idempotent_subst); eauto.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite -(fst tm_tm_open_tm_is_open_subst).
    rewrite (fst tm_tm_open_tm_subst_is_subst_open_tm). simpl. rewrite eq_refl.
    rewrite (fst is_fresh_implies_idempotent_subst); eauto.
    rewrite (snd is_fresh_implies_idempotent_subst); eauto.
    rewrite -(fst tm_tm_open_tm_is_open_subst).
    done.

    apply/tm_freshnessP /fin_inP. eauto.
    move/(snd tm_tm_fv_sub_hfv); eauto.
    move/(fst tm_tm_fv_sub_hfv); eauto.
    eauto.
    apply/tm_freshnessP /fin_inP. eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(fst tm_tm_fv_sub_hfv); eauto.
    apply/fin_inP /tm_freshnessP. eapply freshness_preserved_by_open; eauto. apply /tm_freshnessP /fin_inP. move/(snd tm_tm_fv_sub_hfv); eauto.
    apply/tm_freshnessP /fin_inP. eauto.
    apply/tm_freshnessP /fin_inP. eauto.
  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Admitted.

End PTSO_DEF.

Notation "S ⊢ t : T"     := (@deriv_tm  S t T)      (at level 80, t, T at level 30, no associativity).
Notation "S ⊢ H : M ≡ N" := (@deriv_tm S H M N)    (at level 80, H, M, N at level 30, no associativity).
Notation "S ⊢ M = N"     := (∃ H, S ⊢ H : M ≡ N)    (at level 80, M, N at level 30, no associativity).
Notation "S ⊢ A : B : C" := (S ⊢ A : B ∧ S ⊢ B : C) (at level 80, A, B, C at level 30, no associativity).

Record PTSO_Jdg S := { jdg_tm : Tm S ; jdg_type : Tm S ; jdg_deriv : S ⊢ jdg_tm : jdg_type }.

Definition PTSO_map (S1 S2 : PTS.type) := PTSO_Jdg S1 → PTSO_Jdg S2.
Definition PTSO_morphism {S1 S2 : PTS.type} (f : PTSO_map S1 S2) :=
  ∀ (M N : PTSO_Jdg S1), S1 ⊢ jdg_tm M = jdg_tm N → S2 ⊢ jdg_tm (f M) = jdg_tm (f N).

Inductive LF := LF_Type | LF_Kind.
Inductive LF_Ax : LF → LF → Prop := | LF_Ax_Type_Kind : LF_Ax LF_Type LF_Kind.
Inductive LF_Rl : LF → LF → Prop := | LF_Rl_Type_Type : LF_Rl LF_Type LF_Type | LF_Rl_Type_Kind : LF_Rl LF_Type LF_Kind.

Definition LF_eq (x y : LF): bool :=
  match x, y with
  | LF_Type, LF_Type => true
  | LF_Kind, LF_Kind => true
  | _, _ => false
  end.

Lemma LF_eqP : Equality.axiom LF_eq.
  case=> [] [] /=; econstructor; done.
Qed.

HB.instance Definition _ := hasDecEq.Build LF LF_eqP.
HB.instance Definition _ := isPTS.Build LF LF_Ax LF_Rl.


Inductive SLF := SLF_Type of nat | SLF_Kind of nat.
Inductive SLF_Ax : SLF → SLF → Prop := | SLF_Ax_Type_Kind {n} : SLF_Ax (SLF_Type n) (SLF_Kind n).
Inductive SLF_Rl : SLF → SLF → Prop :=
  | SLF_Rl_Type_Type {n m} : m <= n → SLF_Rl (SLF_Type n) (SLF_Type m)
  | SLF_Rl_Type_Kind {n m} : m < n → SLF_Rl (SLF_Type n) (SLF_Kind m).

Definition SLF_eq (x y : SLF): bool :=
  match x, y with
  | SLF_Type n, SLF_Type m => n == m
  | SLF_Kind n, SLF_Kind m => n == m
  | _, _ => false
  end.

Lemma SLF_eqP : Equality.axiom SLF_eq.
  case=> n [] m /=; by [ right | apply: (iffP eqP) => [-> | [ -> ]] ].
Qed.

HB.instance Definition _ := hasDecEq.Build SLF SLF_eqP.
HB.instance Definition _ := isPTS.Build SLF SLF_Ax SLF_Rl.

Lemma collapse_map : PTSO_map SLF LF.
  case; elim; intros.
  - unshelve econstructor.
    exact: tm_sort LF_Type.
    exact: tm_sort LF_Kind.
    by apply deriv_tm_sort.
  - econstructor. simplify using deriv_tm.
  - destruct a0.
    unshelve econstructor. Focus 3. eapply deriv_tm_fvar. inversion jdg_deriv0; subst.
    exact: tm_fvar (annotated_unfinite s


Definition PTSO_map (S1 S2 : PTS.type) := PTSO_Jdg S1 → PTSO_Jdg S2.
Definition PTSO_morphism {S1 S2 : PTS.type} (f : PTSO_map S1 S2) :=
  ∀ (M N : PTSO_Jdg S1), S1 ⊢ jdg_tm M = jdg_tm N → S2 ⊢ jdg_tm (f M) = jdg_tm (f N).

*)

(*

(***************************************************************************************************)
(***************************************************************************************************)
(******************************************** UNIQUNESS ********************************************)
(***************************************************************************************************)
(***************************************************************************************************)


Definition tm_eq_upto_renaming  (x y : Tm)  := ∃ f, multi_renaming x f = y.
Definition tm_eq_upto_renaming (x y : Tm) := ∃ f, multi_renaming x f = y.

(* Comparableness is up to renaming and resort-ing *)
(* Probably should define this correctly because it will be used in the future with morphisms *)
(* A stratification morphism (any morphism) preserves comparableness since structure needs to stay unchanged *)
Inductive comparable_tm : Tm → Tm → Prop :=
  | comparable_tm_refl {M N}   : tm_eq_upto_renaming M N → comparable_tm M N
  | comparable_tm_sort {s1 s2} : comparable_tm ` s1 ` s2
  | comparable_tm_pi   {A M N} : comparable_tm M N → comparable_tm (Π A, M) (Π A, N).

Local Hint Constructors comparable_tm : core.

Require Import Program.Equality.

(*
Lemma tm_eq_upto_renaming_inv_cast : ∀ M H N G, tm_eq_upto_renaming (M ‼ H) (N ‼ G) → tm_eq_upto_renaming M N ∧ tm_eq_upto_renaming H G.
  rewrite/tm_eq_upto_renaming /tm_eq_upto_renaming /multi_renaming /freshness_support //=.
  move=> M H N G [f H1].
  split.
  - unshelve econstructor. intros. eapply f. eauto.

induction (freshness_support (M ‼ H)).
  - intros.

Lemma comparable_tm_cast_eq : ∀ t H G, comparable_tm (t ‼ H) (t ‼ G) → tm_eq_upto_renaming H G.
  move=> t H G H1.
  dependent induction H1.
  unfold tm_eq_upto_renaming in H0.
  simplify. unfold multi_renaming in H0.

 done. use_hypothesis. done.
  bind* (t ‼ H). bind* (t ‼ G).

  elim.

 . inversion H1; subst. done.
Qe


Lemma comparable_tm_open : ∀ B x y A, comparable_tm (B ⟨ ↜ mk_fvar x A ⟩) (B ⟨ ↜ mk_fvar y A ⟩).
  autounfold. elim=> //= *. repeat open_solve. econstructor.
  inst. simplify using comparable_tm;
*)

Lemma comparable_tm_open_inj : ∀ A B x n, x ♯ A → x ♯ B → comparable_tm (A ⟨ n ↜ x ⟩) (B ⟨ n ↜ x ⟩) → comparable_tm A B.
Admitted.

Lemma comparable_tm_open_tm : ∀ A B N, comparable_tm A B → ∀ n, comparable_tm (A ⟨ n ↜≔ N ⟩) (B ⟨ n ↜≔ N ⟩).
Admitted.

(* Version of "uniqueness of typing" for non-functional PTS. *)
Lemma comparableness_of_typing : ∀ M A, ⊢ M : A → ∀ B, ⊢ M : B → comparable_tm A B.
Admitted. (*
  move=> M A. elim; obvious iter 1 using deriv_tm.
  - generate_fvar x A0. inst. econstructor. eapply comparable_tm_open_inj; eauto; apply tm_tm_in_fv_implies_freshness; eauto.
  - bind (Π A1, B1) as cod. inst. subst. generate_fvar x A0.
    inversion H4; subst; eauto. by apply comparable_tm_open_tm.
  - given (A1 = A0 ∧ B0 = B) by (eapply tm_unique; eauto). by case; subst_top_all.
Qed.
*)

(**************************************** ********** ****************************************)
(**************************************** DERIV TREE ****************************************)
(**************************************** ********** ****************************************)

Inductive deriv_tree_tm : Type :=
  | dt_sort   : deriv_tree_tm
  | dt_fvar   : deriv_tree_tm → deriv_tree_tm
  | dt_pi     : V → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_lam    : V → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_app    : deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_cast   : deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
with deriv_tree_tm : Type :=
  | dt_refl   : deriv_tree_tm → deriv_tree_tm
  | dt_symm   : deriv_tree_tm → deriv_tree_tm
  | dt_tran   : deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_beta   : deriv_tree_tm → deriv_tree_tm
  | dt_iota   : deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_app_eq : deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_pi_eq  : V → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm
  | dt_lam_eq : V → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm → deriv_tree_tm.


Inductive deriv_tree_tm_eq : deriv_tree_tm → deriv_tree_tm → Prop :=
| dt_eq_sort                  : deriv_tree_tm_eq dt_sort dt_sort
| dt_eq_fvar  {a a'}          : deriv_tree_tm_eq a a' → deriv_tree_tm_eq (dt_fvar a) (dt_fvar a')
| dt_eq_pi    {x y a b a' b'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq (dt_pi x a b) (dt_pi y a' b')
| dt_eq_lam   {x y a b a' b'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq (dt_lam x a b) (dt_lam y a' b')
| dt_eq_app   {a a' b b'}     : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq (dt_app a b) (dt_app a' b')
| dt_eq_cast  {a a' b b' c c'}     : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq c c' → deriv_tree_tm_eq (dt_cast a b c) (dt_cast a' b' c')
with deriv_tree_tm_eq : deriv_tree_tm → deriv_tree_tm → Prop :=
| dt_eq_refl  {a a'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq (dt_refl a) (dt_refl a')
| dt_eq_symm  {a a'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq (dt_symm a) (dt_symm a')
| dt_eq_tran  {a a' b b'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq (dt_tran a b) (dt_tran a' b')
| dt_eq_beta  {a a'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq (dt_beta a) (dt_beta a')
| dt_eq_iota  {a a' b b' c c'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq c c' → deriv_tree_tm_eq (dt_iota a b c) (dt_iota a' b' c')
| dt_eq_app_eq {a a' b b' c c' d d'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq c c' → deriv_tree_tm_eq d d' → deriv_tree_tm_eq (dt_app_eq a b c d) (dt_app_eq a' b' c' d')
| dt_eq_pi_eq  {x y a a' b b' c c' d d'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq c c' → deriv_tree_tm_eq d d' → deriv_tree_tm_eq (dt_pi_eq x a b c d) (dt_pi_eq y a' b' c' d')
| dt_eq_lam_eq {x y a a' b b' c c' d d'} : deriv_tree_tm_eq a a' → deriv_tree_tm_eq b b' → deriv_tree_tm_eq c c' → deriv_tree_tm_eq d d' → deriv_tree_tm_eq (dt_lam_eq x a b c d) (dt_lam_eq y a' b' c' d')
.

Local Hint Constructors deriv_tree_tm_eq deriv_tree_tm_eq : core.


Scheme deriv_tree_tm_mut_ind   := Induction for deriv_tree_tm  Sort Prop
  with deriv_tree_tm_mut_ind  := Induction for deriv_tree_tm Sort Prop.

Combined Scheme deriv_tree_tm_tm_mut_ind from deriv_tree_tm_mut_ind, deriv_tree_tm_mut_ind.

Scheme deriv_tree_tm_eq_mut_ind   := Induction for deriv_tree_tm_eq  Sort Prop
  with deriv_tree_tm_eq_mut_ind  := Induction for deriv_tree_tm_eq Sort Prop.

Combined Scheme deriv_tree_tm_tm_eq_mut_ind from deriv_tree_tm_eq_mut_ind, deriv_tree_tm_eq_mut_ind.

Lemma deriv_tree_tm_tm_eq_refl : (∀ a, deriv_tree_tm_eq a a) ∧ (∀ a, deriv_tree_tm_eq a a).
  eapply deriv_tree_tm_tm_mut_ind=> //= *; econstructor; immediate.
Qed.

Lemma deriv_tree_tm_tm_eq_symm : (∀ a b, deriv_tree_tm_eq a b → deriv_tree_tm_eq b a) ∧ (∀ a b, deriv_tree_tm_eq a b → deriv_tree_tm_eq b a).
  eapply deriv_tree_tm_tm_eq_mut_ind=> //= *; econstructor; immediate.
Qed.

Lemma deriv_tree_tm_tm_eq_tran : (∀ a b, deriv_tree_tm_eq a b → ∀ c, deriv_tree_tm_eq b c → deriv_tree_tm_eq a c)
                                ∧ (∀ a b, deriv_tree_tm_eq a b → ∀ c, deriv_tree_tm_eq b c → deriv_tree_tm_eq a c).
  eapply deriv_tree_tm_tm_eq_mut_ind=> //= *; simplify using (deriv_tree_tm_eq, deriv_tree_tm_eq); econstructor; immediate.
Qed.

Inductive dtree_tm : deriv_tree_tm → Tm → Tm → Prop :=
  | dtree_tm_sort {s1 s2} : Ax s1 s2 → dtree_tm  dt_sort ` s1 ` s2
  | dtree_tm_fvar {x A s d1} : dtree_tm d1 A (` s) → dtree_tm (dt_fvar d1 )  (x ^^ A) A
  | dtree_tm_pi   {A B s1 s2 d1 d2} : Rl s1 s2
                              → dtree_tm d1 A (` s1)
                              → ∀ {ℵ₁} {x}, mk_fvar x A ∉ ℵ₁ ∪ tm_hfv B → dtree_tm d2 (B ⟨ ↜ mk_fvar x A ⟩) (` s2)
                              → dtree_tm (dt_pi x d1 d2) (Π A, B) (` s2)
  | dtree_tm_lam  {A B s M d1 d2}  : ∀ {ℵ₁} {x}, mk_fvar x A ∉ ℵ₁ ∪ tm_hfv M ∪ tm_hfv B → dtree_tm d1 (M ⟨ ↜ mk_fvar x A ⟩) (B ⟨ ↜ mk_fvar x A ⟩)
                             → dtree_tm d2 (Π A, B) (` s)
                             → dtree_tm (dt_lam x d1 d2) (λ A, M) (Π A, B)
  | dtree_tm_app {A B M N d1 d2} : dtree_tm d1 M (Π A, B) → dtree_tm d2 N A → dtree_tm (dt_app d1 d2) (M ∙ N) (B ⟨ ↜≔ N ⟩)
  | dtree_tm_cast {A B M H s d1 d2 d3} : dtree_tm d1 M A → dtree_tm d2 B (` s) → dtree_tm d3 H A B → dtree_tm (dt_cast d1 d2 d3) (M ‼ H) B

with dtree_tm : deriv_tree_tm → Tm → Tm → Tm → Prop :=
  | dtree_tm_refl {A B d1} : dtree_tm d1 A B → dtree_tm (dt_refl d1) (ρ A) A A
  | dtree_tm_symm {H A B d1} : dtree_tm d1 H A B → dtree_tm (dt_symm d1) (σ H) B A
  | dtree_tm_tran {H G A B C d1 d2} : dtree_tm d1 H A B → dtree_tm d2 G B C → dtree_tm (dt_tran d1 d2) (H ．G) A C
  | dtree_tm_beta {M N A B d1} : dtree_tm d1 ((λ A, M) ∙ N) B → dtree_tm (dt_beta d1) (β ((λ A, M) ∙ N)) ((λ A, M) ∙ N) (M ⟨ ↜≔ N ⟩)
  | dtree_tm_iota {M A B s H d1 d2 d3} : dtree_tm d1 M A → dtree_tm d2 B ` s → dtree_tm d3 H A B → dtree_tm (dt_iota d1 d2 d3) (ι (M ‼ H)) M (M ‼ H)
  | dtree_tm_pi {A A' B B' s s' H G d1 d2 d3 d4} : dtree_tm d1 (Π A, B) ` s → dtree_tm d2 (Π A', B') ` s'
                                       → dtree_tm d3 H A A' → ∀ ℵ₁ x, mk_fvar x A ∉ ℵ₁ ∪ tm_hfv G ∪ tm_hfv H ∪ tm_hfv B ∪ tm_hfv B' → dtree_tm d4 (G ⟨ ↜ mk_fvar x A ⟩) (B ⟨ ↜ mk_fvar x A ⟩) (B' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                       → dtree_tm (dt_pi_eq x d1 d2 d3 d4) (Π≡ H, G) (Π A , B) (Π A' , B')
  | dtree_tm_lam {A A' M M' B B' H G d1 d2 d3 d4} : dtree_tm d1 (λ A, M) B → dtree_tm d2 (λ A', M') B'
                                      → dtree_tm d3 H A A' →  ∀ ℵ₁ x, mk_fvar x A ∉ ℵ₁ ∪ tm_hfv G ∪ tm_hfv H ∪ tm_hfv M ∪ tm_hfv M' → dtree_tm d4 (G ⟨ ↜ mk_fvar x A ⟩) (M ⟨ ↜ mk_fvar x A ⟩) (M' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩)
                                      → dtree_tm (dt_lam_eq x d1 d2 d3 d4) (λ≡ H, G) (λ A , M) (λ A' , M')
   | dtree_tm_app {M M' N N' B B' H G d1 d2 d3 d4} : dtree_tm d1 (M ∙ N) B → dtree_tm d2 (M' ∙ N') B'
                                        → dtree_tm d3 H M M' → dtree_tm d4 G N N'
                                        → dtree_tm (dt_app_eq d1 d2 d3 d4) (H ∙≡ G) (M ∙ N) (M' ∙ N').

Scheme  dtree_tm_mut_ind := Induction for dtree_tm  Sort Prop
  with dtree_tm_mut_ind := Induction for dtree_tm Sort Prop.

Combined Scheme dtree_tm_tm_mut_ind from dtree_tm_mut_ind, dtree_tm_mut_ind.

Local Hint Constructors dtree_tm dtree_tm : core.

Lemma deriv_implies_deriv_tree : (∀ A B,   ⊢ A : B     → ∃ D, dtree_tm  D   A B) ∧
                                 (∀ H A B, ⊢ H : A ≡ B → ∃ D, dtree_tm D H A B).
  apply deriv_tm_tm_mut_ind; crush.

  generate_fvar v A. inst. simplify. exists (dt_pi v x x0).
  eapply dtree_tm_pi; eauto => *.
  case/fin_in_union; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.

  generate_fvar v A. inst. simplify. exists (dt_lam v x0 x).
  eapply dtree_tm_lam; eauto => *.
  case/fin_in_union. case/fin_in_union; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.

  generate_fvar v A. inst. simplify. exists (dt_pi_eq v x1 x0 x x2).
  eapply dtree_tm_pi; eauto => *.
  case/fin_in_union.  case/fin_in_union. case/fin_in_union. case/fin_in_union; eauto.
  move/(snd tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(snd tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.

  generate_fvar v A. inst. simplify. exists (dt_lam_eq v x1 x0 x x2).
  eapply dtree_tm_lam; eauto => *.
  case/fin_in_union.  case/fin_in_union. case/fin_in_union. case/fin_in_union; eauto.
  move/(snd tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(snd tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
  move/(fst tm_tm_fv_hfv_sub_fv_hafv)=> ?. simplify using @fin_in; eauto.
Qed.

Lemma deriv_tree_implies_deriv : (∀ D A B,   dtree_tm  D   A B → ⊢ A : B) ∧
                                 (∀ D H A B, dtree_tm D H A B → ⊢ H : A ≡ B).
  apply dtree_tm_tm_mut_ind; eauto; intros.
  - eapply deriv_cnstr; eauto.
    have H1: ℵ_ x0 : A, ⊢ B ⟨ ↜ x0 ⟩ : ` s2 ⟨ ↜ x0 ⟩.
    eapply tm_tm_deriv_open_implies_cofinite; eauto. move=> ?. simplify using @fin_in; eauto; simplify using @fin_in.
    destruct H1. econstructor. eauto.
  - eapply deriv_cnstr; eauto. simplify using deriv_tm.
    have H1: ℵ_ x0 : A, ⊢ M ⟨ ↜ x0 ⟩ : B ⟨ ↜ x0 ⟩.
    eapply tm_tm_deriv_open_implies_cofinite; eauto. move=> ?. simplify using @fin_in; eauto; simplify using @fin_in.
    destruct H1. econstructor. eauto.
  - eapply deriv_cnstr; eauto. inversion H0.
    eapply tm_tm_deriv_open_implies_cofinite; eauto. move=> ?. simplify using @fin_in; eauto. simplify using @fin_in; eauto. simplify using @fin_in; eauto. repeat split_not_in_union. done.
  - eapply deriv_cnstr; eauto. inversion H0; subst; inversion H8; subst.
    eapply tm_tm_deriv_open_implies_cofinite; eauto. move=> ?. simplify using @fin_in; eauto. simplify using @fin_in; eauto. simplify using @fin_in; eauto. repeat split_not_in_union. done.
Qed.

(*

Lemma kuk : (∀ (M : Tm) n x y, x ♯ M → y ♯ M → M ⟨ n ↜ x ⟩ = M ⟨ n ↜ y ⟩ → (M ⟨ n ↜ x ⟩ = M) ∨ x = y) ∧ (∀ (H : Tm) n x y,  x ♯ H → y ♯ H →  H ⟨ n ↜ x ⟩ = H ⟨ n ↜ y ⟩ → (H ⟨ n ↜ x ⟩ = H) ∨ x = y).
  split=> M n x y H1 H2; case_eqp on x y; try (by right); move=> H; left;
    given (y ♯ M ⟨ n ↜ x ⟩) as H4 by (apply freshness_preserved_by_open; eauto);
    given (x ♯ M ⟨ n ↜ y ⟩) as H5 by (apply freshness_preserved_by_open; eauto);
    apply (f_equal (fun z => z ⟨ n ↝ x ⟩)) in H;
    rewrite freshness_idempotent_open_close in H; eauto;
    rewrite (freshness_idempotent_close n H5) in H;
    symmetry in H; eapply idempotent_open_renaming; eauto
  .
Qed.
*)
Theorem unique_deriv_tree_ext : (∀ D   A B, dtree_tm  D A   B → ∀ D' A'    B', dtree_tm  D' A'    B' → comparable_tm A A' → deriv_tree_tm_eq  D D') ∧
                                (∀ D H A B, dtree_tm D H A B → ∀ D' H' A' B', dtree_tm D' H' A' B'                       → deriv_tree_tm_eq D D').
  apply dtree_tm_tm_mut_ind=> //=; eauto; intros.
  - simplify using (dtree_tm, comparable_tm). simplify using (dtree_tm, comparable_tm); eauto
  - simplify using (dtree_tm, comparable_tm). simplify using (dtree_tm, comparable_tm); eauto.
  - simplify using (dtree_tm, comparable_tm).
    + simplify using (dtree_tm, comparable_tm).
      econstructor. eauto. eapply H0. eauto.
      f_equal.
      have: d2 = d4. use_hypothesis. eauto.
      rewrite (H d4 _ _ H9).
    + inversion H1; subst.
      rewrite (H d3 _ _ H6 comparable_tm_refl).
      rewrite (H0 d4 _ _ H10 comparable_tm_fvar).  done.
    + autounfold in *. simpl in *. destruct M; immediate. repeat open_solve. repeat open_solve.
      simplify. inversion H1; subst.
       rewrite (H d3 _ _ H6 comparable_tm_fvar).
       erewrite (H0 d4 _ _ H10).  done.
       autounfold in *. simpl.
       have ->: (mk_fvar x (tm_open_fvar 0 (mk_fvar x0 C) M1)) = (mk_fvar x1 (tm_open_fvar 0 (mk_fvar y C) M1)). admit.






simplify using (dtree_tm, comparable_tm). simplify using (dtree_tm, comparable_tm).

    erewrite (H d3); eauto. erewrite (H0 d4); eauto.
    autounfold in *. simpl in *. destruct M; simpl in *; immediate. repeat open_solve. repeat open_solve. simplify. inversion H1; subst.
    rewrite (H d3 _ _ H5 comparable_tm_fvar).
    have: comparable_tm (tm_open_fvar 0 (mk_fvar x0 C) M1) (tm_open_fvar 0 (mk_fvar x1 (tm_open_fvar 0 (mk_fvar y C) M1)) (tm_open_fvar 1 (mk_fvar y C) M2)).
    (M1 ⟨ 0 ↜ (mk_fvar x0 C) ⟩) (M2 ⟨ 1 ↜ mk_fvar y C ⟩ ⟨ 0 ↜ mk_fvar x1 (M1 ⟨ 0 ↜ mk_fvar y C ⟩)))
    apply comparable_tm_fvar.

autounfold in *. simpl in *. Check(H d4 _ _ H9).


simplify. inversion H0; subst. by rewrite (H d0 _ _ H7 comparable_tm_refl).
    repeat open_solve. simplify. inversion H0; subst. by rewrite (H d0 _ _ H7 comparable_tm_refl).


  - simplify using (dtree_tm, comparable_tm). simplify using (dtree_tm, comparable_tm).
    erewrite (H d3); eauto. erewrite (H0 d4); eauto. admit.
  - simplify using (dtree_tm, comparable_tm).
    erewrite (H d3); eauto. erewrite (H0 d4); eauto. autounfold. simpl. eauto.
  - simplify using (dtree_tm, comparable_tm). simplify using (dtree_tm, comparable_tm).
    erewrite (H d3); eauto. erewrite (H0 d4); eauto. autounfold. simpl. admit.


Inductive deriv_tree : Type :=
  | dtree_node : list (deriv_tree + {A : Tm & { ℵ₁ : fin fvar & ∀ x : V, mk_fvar x A ∉ ℵ₁ → deriv_tree } }) → deriv_tag → deriv_tree.

Definition dtree_empty t := dtree_node nil t.

Open Scope list_scope.

Inductive dtree_tm : deriv_tree →  Tm → Tm → Prop :=
  | dtree_tm_sort {s1 s2} : Ax s1 s2 → dtree_tm  (dtree_empty dt_sort) ` s1 ` s2
  | dtree_tm_fvar {x A s d1} : dtree_tm d1 A (` s) → dtree_tm (dtree_node (inl d1 :: nil) dt_fvar)  (x ^^ A) A
  | dtree_tm_pi   {A B s1 s2 d1} : Rl s1 s2
                              → dtree_tm d1 A (` s1)
                              → ∀ {ℵ₁} {d2}, (∀ x (h : mk_fvar x A ∉ ℵ₁), dtree_tm (d2 x h)  (B ⟨ ↜ mk_fvar x A ⟩) (` s2))
                              → dtree_tm (dtree_node (inl d1 :: inr (existT _ A (existT _ ℵ₁ d2)) :: nil) dt_pi) (Π A, B) (` s2)
  | dtree_tm_lam  {A B s M d2}  : ∀ {ℵ₁} {d1}, (∀ x (h :mk_fvar x A ∉ ℵ₁),  dtree_tm (d1 x h) (M ⟨ ↜ mk_fvar x A ⟩) (B ⟨ ↜ mk_fvar x A ⟩))
                             → dtree_tm d2 (Π A, B) (` s)
                             → dtree_tm (dtree_node (inr (existT _ A (existT _ ℵ₁ d1)) :: inl d2 :: nil) dt_lam) (λ A, M) (Π A, B)
  | dtree_tm_app {A B M N d1 d2} : dtree_tm d1 M (Π A, B) → dtree_tm d2 N A → dtree_tm (dtree_node (inl d1 :: inl d2 :: nil) dt_app) (M ∙ N) (B ⟨ ↜≔ N ⟩)
  | dtree_tm_cast {A B M H s d1 d2 d3} : dtree_tm d1 M A → dtree_tm d2 B (` s) → dtree_tm d3 H A B → dtree_tm (dtree_node (inl d1 :: inl d2 :: inl d3 :: nil) dt_cast) (M ‼ H) B

with dtree_tm : deriv_tree → Tm → Tm → Tm → Prop :=
  | dtree_tm_refl {A B d1} : dtree_tm d1 A B → dtree_tm (dtree_node (inl d1 :: nil) dt_refl) (ρ A) A A.
  | dtree_tm_symm {H A B d1} : dtree_tm d1 H A B → dtree_tm (dtree_node (inl d1 :: nil) dt_symm) (σ H) B A
  | dtree_tm_tran {H G A B C d1 d2} : dtree_tm d1 H A B → dtree_tm d2 G B C → dtree_tm (dtree_node (inl d1 :: inl d2 :: nil) dt_tran) (H ．G) A C
  | dtree_tm_beta {M N A B d1} : dtree_tm d1 ((λ A, M) ∙ N) B → dtree_tm (dtree_node (inl d1 :: nil) dt_beta) (β ((λ A, M) ∙ N)) ((λ A, M) ∙ N) (M ⟨ ↜≔ N ⟩)
  | dtree_tm_iota {M A B s H d1 d2 d3} : dtree_tm d1 M A → dtree_tm d2 B ` s → dtree_tm d3 H A B → dtree_tm (dtree_node (inl d1 :: inl d2 :: inl d3 :: nil) dt_iota) (ι (M ‼ H)) M (M ‼ H)
  | dtree_tm_pi {A A' B B' s s' H G d1 d2 d3} : dtree_tm d1 (Π A, B) ` s → dtree_tm d2 (Π A', B') ` s'
                                       → dtree_tm d3 H A A' → ∀ {ℵ₁} {d4}, (∀ x (h : mk_fvar x A ∉ ℵ₁), dtree_tm (d4 x h) (G ⟨ ↜ mk_fvar x A ⟩) B (B' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩))
                                       → dtree_tm (dtree_node (inl d1 :: inl d2 :: inl d3 :: inr (existT _ A (existT _ ℵ₁ d4)) :: nil) dt_pi_eq) (Π≡ H, G) (Π A , B) (Π A' , B')
  | dtree_tm_lam {A A' M M' B B' H G d1 d2 d3} : dtree_tm d1 (λ A, M) B → dtree_tm d2 (λ A', M') B'
                                      → dtree_tm d3 H A A' →  ∀ {ℵ₁} {d4}, (∀ x (h : mk_fvar x A ∉ ℵ₁), dtree_tm (d4 x h) (G ⟨ ↜ mk_fvar x A ⟩) M (M' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩))
                                      → dtree_tm (dtree_node (inl d1 :: inl d2 :: inl d3 :: inr (existT _ A (existT _ ℵ₁ d4)) :: nil) dt_lam_eq) (λ≡ H, G) (λ A , M) (λ A' , M')
   | dtree_tm_app {M M' N N' B B' H G d1 d2 d3 d4} : dtree_tm d1 (M ∙ N) B → dtree_tm d2 (M' ∙ N') B'
                                        → dtree_tm d3 H M M' → dtree_tm d4 G N N'
                                        → dtree_tm (dtree_node (inl d1 :: inl d2 :: inl d3 :: inl d4 :: nil) dt_app_eq) (H ∙≡ G) (M ∙ N) (M' ∙ N').
Inductive deriv_tm_ : Tm → Tm → Prop :=
  | deriv_tm_sort__ {s1 s2} : Ax s1 s2 → deriv_tm_ ` s1 ` s2
  | deriv_tm_fvar__ {x A s} : deriv_tm_ A  ` s → deriv_tm_ (x ^^ A)  A
  | deriv_tm_pi__   {A B s1 s2} : Rl s1 s2 → deriv_tm_ A  ` s1
                              → ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → deriv_tm_ (B ⟨ ↜ mk_fvar x A ⟩)  ` s2)
                              → deriv_tm_ (Π A, B)  ` s2
  | deriv_tm_lam__  {A B s M}  : ∀ {ℵ₁}, (∀ x, mk_fvar x A ∉ ℵ₁ → deriv_tm_ (M ⟨ ↜ mk_fvar x A ⟩)  (B ⟨ ↜ mk_fvar x A ⟩))
                             → deriv_tm_ (Π A, B)  ` s
                             → deriv_tm_ (λ A, M) (Π A, B)
  | deriv_tm_app__ {A B M N} : deriv_tm_ M  (Π A, B) → deriv_tm_ N  A → deriv_tm_ (M ∙ N)  (B ⟨ ↜≔ N ⟩)
  | deriv_tm_cast__ {A B M H s} : deriv_tm_ M  A → deriv_tm_ B  ` s → deriv_tm_ H  A  B → deriv_tm_ (M ‼ H)  B

with deriv_tm_ : Tm → Tm → Tm → Prop :=
  | deriv_tm_refl__ {A B} : deriv_tm_ A  B →  deriv_tm_ ρ A  A  A
  | deriv_tm_symm__ {H A B} : deriv_tm_ H  A  B → deriv_tm_ σ H  B  A
  | deriv_tm_tran__ {H G A B C} : deriv_tm_ H  A  B → deriv_tm_ G  B  C → deriv_tm_ (H ．G)  A  C
  | deriv_tm_beta__ {M N A B} : deriv_tm_ ((λ A, M) ∙ N)  B → deriv_tm_ β ((λ A, M) ∙ N)  ((λ A, M) ∙ N)  (M ⟨ ↜≔ N ⟩)
  | deriv_tm_iota__ {M A B s H} : deriv_tm_ M  A → deriv_tm_ B  ` s → deriv_tm_ H  A  B → deriv_tm_ (ι (M ‼ H))  M  (M ‼ H)
  | deriv_tm_pi__ {A A' B B' s s' H G} : deriv_tm_ (Π A, B)  ` s → deriv_tm_ (Π A', B')  ` s'
                                       → deriv_tm_ H  A  A' → ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → deriv_tm_ (G ⟨ ↜ mk_fvar x A ⟩)  B  (B' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩))
                                       → deriv_tm_ (Π≡ H, G)  (Π A , B)  (Π A' , B')
  | deriv_tm_lam__ {A A' M M' B B' H G} : deriv_tm_ (λ A, M) B → deriv_tm_ (λ A', M')  B'
                                      → deriv_tm_ H  A  A' →  ∀ ℵ₁, (∀ x, mk_fvar x A ∉ ℵ₁ → deriv_tm_ (G ⟨ ↜ mk_fvar x A ⟩) M (M' ⟨ ↜≔ (mk_fvar x A) ‼ H ⟩))
                                      → deriv_tm_ (λ≡ H, G)  (λ A , M)  (λ A' , M')
   | deriv_tm_app__ {M M' N N' B B' H G} : deriv_tm_ (M ∙ N)  B → deriv_tm_ (M' ∙ N')  B'
                                        → deriv_tm_ H  M  M' → deriv_tm_ G  N  N'
                                        → deriv_tm_ (H ∙≡ G)  (M ∙ N)  (M' ∙ N').
*)
