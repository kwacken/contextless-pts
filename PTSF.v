Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import Utf8.

From ZTactics Require Import Generic.
Require Import PTS Finite Unfinite OCSet LNSet.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.

Section PSTF.

Variable Sorts : PTS.type.
Variable V     : Generative.type.

Inductive Tm : Type :=
  | tm_sort : Sorts → Tm
  | tm_bvar : nat  → Tm

  | tm_fvar : ∀ (a : Tm), Annotated V a → Tm
  | tm_cast : Tm → Prf → Tm

  | tm_app  : Tm → Tm  → Tm

  | tm_binder : binder → Tm → Tm → Tm

with Prf : Type :=
  | prf_refl :  Tm → Prf
  | prf_symm : Prf → Prf
  | prf_tran : Prf → Prf → Prf

  | prf_app  : Prf → Prf → Prf

  | prf_binder : binder → Prf → Prf → Prf

  | prf_beta : Tm → Prf
  | prf_iota : Tm → Prf
.

Declare Scope PTSF_scope.
Delimit Scope PTSF_scope with F.

Notation "` I"     := (tm_sort I)   (at level 1)  : PTSF_scope.
Notation "♭ N"     := (tm_bvar N)   (at level 1)  : PTSF_scope.
Notation "X ^^ A"  := (tm_fvar (annotated_unfinite A X)) (at level 10)  : PTSF_scope.
Notation "A ‼ B"   := (tm_cast A B) (at level 15, left  associativity) : PTSF_scope.
Notation "M ∙ N"   := (tm_app  M N) (at level 15, left  associativity) : PTSF_scope.
Notation "'λ' A ,  B" := (tm_binder binder_lambda A B) (at level 20, A at level 200, right associativity) : PTSF_scope.
Notation "'Π' A ,  B" := (tm_binder binder_pi     A B) (at level 20, A at level 200, right associativity) : PTSF_scope.

Notation "'ρ' I"   := (prf_refl I)                  (at level 6)  : PTSF_scope.
Notation "'σ' N"   := (prf_symm N)                  (at level 6)  : PTSF_scope.
Notation "M ． N"   := (prf_tran M N)                (at level 25, left associativity)  : PTSF_scope.
Notation "'β' M"   := (prf_beta M)                  (at level 6) : PTSF_scope.
Notation "'ι' M"   := (prf_iota M)                  (at level 6) : PTSF_scope.
Notation "M ∙≡ N"  := (prf_app M N)                 (at level 15, left  associativity) : PTSF_scope.
Notation "'λ≡' A ,  B" := (prf_binder binder_lambda A B) (at level 20, A at level 200, right associativity) : PTSF_scope.
Notation "'Π≡' A ,  B" := (prf_binder binder_pi     A B) (at level 20, A at level 200, right associativity) : PTSF_scope.

Open Scope PTSF_scope.

Scheme tm_mut_ind  := Induction for Tm Sort Prop
with   prf_mut_ind := Induction for Prf Sort Prop.

Scheme tm_mut_nodep  := Minimality for Tm Sort Prop
with   prf_mut_nodep := Minimality for Prf Sort Prop.

Scheme tm_mut_elim  := Elimination for Tm Sort Prop
with   prf_mut_elim := Elimination for Prf Sort Prop.

Scheme tm_mut_rec  := Induction for Tm Sort Set
with   prf_mut_rec := Induction for Prf Sort Set.

Scheme tm_mut_rect  := Induction for Tm Sort Type
with   prf_mut_rect := Induction for Prf Sort Type.

Combined Scheme tm_prf_mut_ind   from tm_mut_ind,   prf_mut_ind.
Combined Scheme tm_prf_mut_nodep from tm_mut_nodep, prf_mut_nodep.
Combined Scheme tm_prf_mut_elim  from tm_mut_elim,  prf_mut_elim.
Combined Scheme tm_prf_mut_rec   from tm_mut_rec,   prf_mut_rec.
Combined Scheme tm_prf_mut_rect  from tm_mut_rect,  prf_mut_rect.

(******************** Variables ********************)

Notation fvar a   := (@Annotated V Tm a).
Notation free_var := (@Annotated_box V Tm).

Definition fvar_as_tm     {a} (v : fvar a)   := tm_fvar v.
Definition free_var_as_tm     (v : free_var) := tm_fvar (annotated_unbox v).

Coercion free_var_as_tm : free_var >-> Tm.

Fixpoint tm_eq (a b : Tm) : bool :=
  match a, b with
  | ` s1, ` s2     => s1 == s2
  | ♭ n , ♭ m      => n == m
  | x ^^ A, y ^^ B => (tm_eq A B) && (x == y)
  | M ∙ N, A ∙ B   => tm_eq M A && tm_eq N B
  | M ‼ H, N ‼ G   => tm_eq M N && prf_eq H G
  | tm_binder b M N, tm_binder b' A B => (b == b') && tm_eq M A && tm_eq N B
  | _, _ => false
 end
with prf_eq (a b : Prf) : bool :=
  match a, b with
  | ρ M, ρ N => tm_eq M N
  | σ H, σ G => prf_eq H G
  | β M, β N => tm_eq M N
  | ι M, ι N => tm_eq M N
  | H ． H', G ． G'       => prf_eq H G && prf_eq H' G'
  | H ∙≡ H', G ∙≡ G'       => prf_eq H G && prf_eq H' G'
  | prf_binder b H H', prf_binder b' G G' => (b == b') && prf_eq H G && prf_eq H' G'
  | _, _ => false
  end.

Ltac case_eqP :=
  let E := fresh "E" in
  case E: _ / eqP => //=.

Ltac rwc := try_until ltac:(fun x => rewrite x; clear x; crush).

Ltac destruct_free_var :=
  match goal with
  | [ H : free_var |- _ ] => destruct H
  | [ H : fvar ?E  |- _ ] => destruct H
  end.

Ltac open_solve := (case_eqP || destruct_free_var); obvious.

Lemma tm_prf_eqP : (forall x y, reflect (x = y) ( tm_eq x y)) *
                   (forall x y, reflect (x = y) (prf_eq x y)).
  apply tm_prf_mut_rect; intros; repeat destruct_free_var; destruct y; obvious; repeat destruct_free_var; apply/iffP.
  - apply/eqP. obvious. obvious.
  - apply/eqP. obvious. obvious.
  - apply/andP. move=> [] /X ? /eqP ?; by subst. move=> [] /X ? ? /eqP ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /andP [] /eqP ? /X ? /X0 ?; by subst. move=> [] /eqP ? /X ? /X0 ?. split; eauto. by apply/andP.
  - apply/X. obvious. obvious.
  - apply/X. obvious. obvious.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /X ? /X0 ?; by subst. move=> [] /X ? /X0 ?; by subst.
  - apply/andP. move=> [] /andP [] /eqP ? /X ? /X0 ?; by subst. move=> [] /eqP ? /X ? /X0 ?. split; eauto. by apply/andP.
  - apply/X. obvious. obvious.
  - apply/X. obvious. obvious.
Qed.

HB.instance Definition _ := hasDecEq.Build Tm  (fst tm_prf_eqP).
HB.instance Definition _ := hasDecEq.Build Prf (snd tm_prf_eqP).

Fixpoint tm_open (i : nat) (v : free_var) (M : Tm) : Tm :=
  match M with
  | ` s    => ` s
  | ♭ n    => if n == i then free_var_as_tm v else ♭ n
  | x ^^ A => x ^^ A
  | M ∙ N  => (tm_open i v M) ∙ (tm_open  i v N)
  | M ‼ H  => (tm_open i v M) ‼ (prf_open i v H)
  | tm_binder b M N => tm_binder b (tm_open i v M) (tm_open (S i) v N)
 end
with prf_open (i : nat) (v : free_var) (H : Prf) : Prf :=
  match H with
  | ρ M    => ρ (tm_open i v M)
  | σ H    => σ (prf_open i v H)
  | β M    => β (tm_open i v M)
  | ι M    => ι (tm_open i v M)
  | H ． G => (prf_open i v H) ． (prf_open i v G)
  | H ∙≡ G => (prf_open i v H) ∙≡ (prf_open i v G)
  | prf_binder b H G => prf_binder b (prf_open i v H) (prf_open (S i) v G)
  end.

Fixpoint tm_close (i : nat) (v : free_var) (M : Tm) : Tm :=
  match M with
  | ` s    => ` s
  | ♭ n    => ♭ n
  | x ^^ A => if free_var_as_tm v == (x ^^ A) then ♭ i else x ^^ A
  | M ∙ N  => (tm_close i v M) ∙ (tm_close  i v N)
  | M ‼ H  => (tm_close i v M) ‼ (prf_close i v H)
  | tm_binder b M N => tm_binder b (tm_close i v M) (tm_close (S i) v N)
 end
with prf_close (i : nat) (v : free_var) (H : Prf) : Prf :=
  match H with
  | ρ M    => ρ (tm_close i v M)
  | σ H    => σ (prf_close i v H)
  | β M    => β (tm_close i v M)
  | ι M    => ι (tm_close i v M)
  | H ． G => (prf_close i v H) ． (prf_close i v G)
  | H ∙≡ G => (prf_close i v H) ∙≡ (prf_close i v G)
  | prf_binder b H G => prf_binder b (prf_close i v H) (prf_close (S i) v G)
  end.

Lemma tm_prf_open_idempotent :
  (∀ {X : Tm}  i a b, tm_open  i a (tm_open  i b X) = tm_open  i b X) ∧
  (∀ {X : Prf} i a b, prf_open i a (prf_open i b X) = prf_open i b X).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_prf_close_idempotent :
  (∀ {X : Tm}  i j a, tm_close  i a (tm_close  j a X) = tm_close  j a X) ∧
  (∀ {X : Prf} i j a, prf_close i a (prf_close j a X) = prf_close j a X).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_prf_open_close_is_close :
  (∀ {X : Tm}  i a, tm_close  i a (tm_open  i a X) = tm_close  i a X) ∧
  (∀ {X : Prf} i a, prf_close i a (prf_open i a X) = prf_close i a X).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_prf_close_open_is_open :
  (∀ {X : Tm} i a, tm_open i a (tm_close i a X) = tm_open i a X) ∧
  (∀ {X : Prf} i a, prf_open i a (prf_close i a X) = prf_open i a X).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.

Lemma tm_prf_open_comm :
  (∀ {X : Tm} i j a b, i ≠ j → tm_open i a (tm_open j b X) = tm_open j b (tm_open i a X)) ∧
  (∀ {X : Prf} i j a b, i ≠ j → prf_open i a (prf_open j b X) = prf_open j b (prf_open i a X)).
apply tm_prf_mut_ind; obvious; repeat open_solve; rwc; rwc. Qed.


Lemma tm_prf_close_comm :
  (∀ {X : Tm} i j a b, a ≠ b → tm_close i a (tm_close j b X) = tm_close j b (tm_close i a X)) ∧
  (∀ {X : Prf} i j a b, a ≠ b → prf_close i a (prf_close j b X) = prf_close j b (prf_close i a X)).
apply tm_prf_mut_ind; obvious; repeat open_solve; try rwc; try rwc. do 4 revert_top.
  move=> [] ? ? ? ? [] ? ? ? ?. subst. done.
Qed.

Lemma tm_prf_close_open_comm :
  (∀ {X : Tm} i j a b, i ≠ j → a ≠ b → tm_open i a (tm_close j b X) = tm_close j b (tm_open i a X)) ∧
  (∀ {X : Prf} i j a b, i ≠ j → a ≠ b → prf_open i a (prf_close j b X) = prf_close j b (prf_open i a X)).
apply tm_prf_mut_ind; obvious; repeat open_solve; try rwc; try rwc. do 2 revert_top.
  move=> [] *. subst. done. Qed.

Lemma tm_prf_open_double_perm :
  (∀ {X : Tm} i j a b, tm_open i b (tm_close i a (tm_open j b X)) = tm_open j b (tm_close j a (tm_open i a X))) ∧
  (∀ {X : Prf} i j a b, prf_open i b (prf_close i a (prf_open j b X)) = prf_open j b (prf_close j a (prf_open i a X))).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.


Lemma tm_prf_close_double_perm :
  (∀ {X : Tm} i j a b, tm_close j a (tm_open i a (tm_close j b X)) = tm_close j b (tm_open i b (tm_close i a X))) ∧
  (∀ {X : Prf} i j a b, prf_close j a (prf_open i a (prf_close j b X)) = prf_close j b (prf_open i b (prf_close i a X))).
apply tm_prf_mut_ind; obvious; repeat open_solve. Qed.

HB.instance Definition _ :=
  (isOC.Build free_var Tm
         (proj1 tm_prf_open_idempotent)
         (proj1 tm_prf_close_idempotent)
         (proj1 tm_prf_open_close_is_close)
         (proj1 tm_prf_close_open_is_open)
         (proj1 tm_prf_open_comm)
         (proj1 tm_prf_close_comm)
         (proj1 tm_prf_close_open_comm)
         (proj1 tm_prf_open_double_perm)
         (proj1 tm_prf_close_double_perm)).

HB.instance Definition _ :=
  (isOC.Build free_var Prf
         (proj2 tm_prf_open_idempotent)
         (proj2 tm_prf_close_idempotent)
         (proj2 tm_prf_open_close_is_close)
         (proj2 tm_prf_close_open_is_open)
         (proj2 tm_prf_open_comm)
         (proj2 tm_prf_close_comm)
         (proj2 tm_prf_close_open_comm)
         (proj2 tm_prf_open_double_perm)
         (proj2 tm_prf_close_double_perm)).


Fixpoint tm_fv (M : Tm) : fin free_var :=
  match M with
  | ` s    => {}
  | ♭ n    => {}
  | tm_fvar _ a => {{ annotated_box a }}
  | M ∙ N  => (tm_fv M) ∪ (tm_fv  N)
  | M ‼ H  => (tm_fv M) ∪ (prf_fv H)
  | tm_binder b M N => (tm_fv M) ∪ (tm_fv N)
 end
with prf_fv (H : Prf) : fin free_var :=
  match H with
  | ρ M    => tm_fv M
  | σ H    => prf_fv H
  | β M    => tm_fv M
  | ι M    => tm_fv M
  | H ． G => (prf_fv H) ∪ (prf_fv G)
  | H ∙≡ G => (prf_fv H) ∪ (prf_fv G)
  | prf_binder b H G => (prf_fv H) ∪ (prf_fv G)
  end.

Fixpoint tm_mi (M : Tm) : nat :=
  match M with
  | ` s    => 0
  | ♭ n    => n.+1
  | x ^^ A => 0
  | M ∙ N  => maxn (tm_mi M) (tm_mi  N)
  | M ‼ H  => maxn (tm_mi M) (prf_mi H)
  | tm_binder b M N => maxn (tm_mi M) (tm_mi N).-1
 end
with prf_mi (H : Prf) : nat :=
  match H with
  | ρ M    => tm_mi M
  | σ H    => prf_mi H
  | β M    => tm_mi M
  | ι M    => tm_mi M
  | H ． G => maxn (prf_mi H) (prf_mi G)
  | H ∙≡ G => maxn (prf_mi H) (prf_mi G)
  | prf_binder b H G => maxn (prf_mi H) (prf_mi G).-1
  end.

Fixpoint tm_lc (m : nat) (M : Tm) : Prop :=
  match M with
  | ` s    => true
  | ♭ n    => n < m
  | x ^^ A => true
  | M ∙ N  => (tm_lc m M) ∧ (tm_lc m N)
  | M ‼ H  => (tm_lc m M) ∧ (prf_lc m H)
  | tm_binder b M N => (tm_lc m M) ∧ (tm_lc (S m) N)
 end
with prf_lc (m : nat) (H : Prf) : Prop :=
  match H with
  | ρ M    => tm_lc m M
  | σ H    => prf_lc m H
  | β M    => tm_lc m M
  | ι M    => tm_lc m M
  | H ． G => (prf_lc m H) ∧ (prf_lc m G)
  | H ∙≡ G => (prf_lc m H) ∧ (prf_lc m G)
  | prf_binder b H G => (prf_lc m H) ∧ (prf_lc (S m) G)
  end.

Definition tm_is_locally_closed (n : nat)        (X : Tm): bool := tm_mi X <= n.
Definition tm_is_fresh         (a : free_var) (X : Tm): bool := ~~ (a ∈? tm_fv X).

Definition prf_is_locally_closed (n : nat)        (X : Prf): bool := prf_mi X <= n.
Definition prf_is_fresh         (a : free_var) (X : Prf): bool := ~~ (a ∈? prf_fv X).


Lemma local_closedness_implies_lc :  (∀ (x : Tm)  (i : nat), (i ≻ x) → (tm_lc  i x)) ∧
                                     (∀ (x : Prf) (i : nat), (i ≻ x) → (prf_lc i x)).
  rewrite /local_closedness /open.
  apply tm_prf_mut_ind; obvious.
  - apply/(@contra_ltn 0 i.+1). move/H => [[]]. rewrite eq_refl //. lia.
  - by destruct_free_var.
  all: (try (using_hypothesis; inst; revert_top; move => [? []] *; eauto)).
  - using_hypothesis.
    have: i <= j.-1. lia.
    move=> H3.
    move: (H1 _ H3). rewrite prednK. move=> [x []] *. eauto. lia.
  - using_hypothesis.
    have: i <= j.-1. lia.
    move=> H3.
    move: (H1 _ H3). rewrite prednK. move=> [x []] *. eauto. lia.
Qed.

Lemma lc_implies_is_locally_closed :  (∀ (x : Tm)  (i : nat), (tm_lc  i x) → (i ≻ x)) ∧
                                     (∀ (x : Prf) (i : nat), (prf_lc i x) → (i ≻ x)).
  rewrite /local_closedness /open.
  apply tm_prf_mut_ind; obvious; exists (choose_annotated_box (♭ 0) {});
  have: i.+1 <= j.+1; try lia; give (i.+1); give (j.+1); move=> * //=;
  by first [ case_eqP; lia | destruct_free_var | inst; repeat simplify; move=> *; f_equal; eapply idempotent_open_renaming; eauto ].
Qed.

Lemma local_closedness_iff_lc :  (∀ (x : Tm)  (i : nat), (tm_lc  i x) ↔ (i ≻ x)) ∧
                                 (∀ (x : Prf) (i : nat), (prf_lc i x) ↔ (i ≻ x)).
  obvious; by [ apply local_closedness_implies_lc | apply lc_implies_is_locally_closed ].
Qed.

Lemma lc_as_dec : (∀ (x : Tm)  (i : nat), (tm_lc  i x) → (tm_is_locally_closed  i x)) ∧
                  (∀ (x : Prf) (i : nat), (prf_lc i x) → (prf_is_locally_closed i x)).
  rewrite /tm_is_locally_closed /prf_is_locally_closed.
  apply tm_prf_mut_ind; obvious; by first [ destruct_free_var | give (i.+1) => *; inst; subst; lia ].
Qed.

Ltac using_hypothesis' :=
  repeat (match goal with | [ H : _ |- _ ] => eapply H end; eauto).

Lemma dec_as_lc : (∀ (x : Tm)  (i : nat), (tm_is_locally_closed  i x) → (tm_lc  i x)) ∧
                  (∀ (x : Prf) (i : nat), (prf_is_locally_closed i x) → (prf_lc i x)).
  rewrite /tm_is_locally_closed /prf_is_locally_closed.
  apply tm_prf_mut_ind; obvious; by first [ destruct_free_var | using_hypothesis'; lia ].
Qed.

Lemma lc_iff_dec : (∀ (x : Tm)  (i : nat), (tm_lc  i x) ↔ (tm_is_locally_closed  i x)) ∧
                   (∀ (x : Prf) (i : nat), (prf_lc i x) ↔ (prf_is_locally_closed i x)).
  obvious; by [ apply lc_as_dec | apply dec_as_lc ].
Qed.

Lemma tm_prf_is_locally_closedP : (∀ (x : Tm)  (i : nat), reflect (i ≻ x) (tm_is_locally_closed  i x)) *
                          (∀ (x : Prf) (i : nat), reflect (i ≻ x) (prf_is_locally_closed i x)).
  split=> *; apply/equivP; first [ apply Bool.iff_reflect | apply local_closedness_iff_lc ]; apply lc_iff_dec.
Qed.

Lemma freshness_implies_is_fresh  : (∀ (x : Tm)  a, ∀ n, x ⟨ n ↝ a ⟩ = x → (tm_is_fresh a x)) ∧
                                    (∀ (x : Prf) a, ∀ n, x ⟨ n ↝ a ⟩ = x → (prf_is_fresh a x)).
  rewrite /freshness /tm_is_fresh /prf_is_fresh /close.
  apply tm_prf_mut_ind.
  - obvious.
  - obvious.
  - move=> /= a b []. rewrite /free_var_as_tm => ? ? [] //= ? [] //= ? ?.
    case_eqP. move=> *. apply/eqP => [] [] *. subst. done.
  - obvious. apply/orP => * []; apply/negP; eauto.
  - obvious. apply/orP => * []; apply/negP; eauto.
  - move=> //= *. revert_top. case=> *. apply/orP => * []; apply/negP; eauto.
  - obvious.
  - obvious.
  - obvious. apply/orP => * []; apply/negP; eauto.
  - obvious. apply/orP => * []; apply/negP; eauto.
  - move=> //= *. revert_top. case=> *. apply/orP => * []; apply/negP; eauto.
  - obvious.
  - obvious.
Qed.

Lemma is_fresh_implies_freshness  : (∀ (x : Tm)  a n, (tm_is_fresh a x)  → x ⟨ n ↝ a ⟩ = x) ∧
                                    (∀ (x : Prf) a n, (prf_is_fresh a x) → x ⟨ n ↝ a ⟩ = x).
  rewrite /freshness /tm_is_fresh /prf_is_fresh /close.
  apply tm_prf_mut_ind; obvious; revert_top;
    first [ move/eqP; repeat destruct_free_var; rewrite /free_var_as_tm //; case_eqP; crush
          | move/orP; intros ]; f_equal; obvious.
Qed.

Lemma freshness_iff_is_fresh  : (∀ (x : Tm)  a, (a ♯ x) ↔ (tm_is_fresh a x)) ∧
                                (∀ (x : Prf) a, (a ♯ x) ↔ (prf_is_fresh a x)).
  obvious; [ eapply (fst freshness_implies_is_fresh)
           | eapply (fst is_fresh_implies_freshness)
           | eapply (snd freshness_implies_is_fresh)
           | eapply (snd is_fresh_implies_freshness) ]; eauto.
Qed.

Lemma tm_prf_freshnessP : (∀ (x : Tm)  a, reflect (a ♯ x) (tm_is_fresh  a x)) *
                          (∀ (x : Prf) a, reflect (a ♯ x) (prf_is_fresh a x)).
  split=> *; apply Bool.iff_reflect; apply freshness_iff_is_fresh.
Qed.

Lemma tm_prf_freshness_from_fv : (∀ (x : Tm)  {V} f (a : V), (f a) ∉ (tm_fv  x) → (f a ♯ x)) ∧
                                 (∀ (x : Prf) {V} f (a : V), (f a) ∉ (prf_fv x) → (f a ♯ x)).
  apply tm_prf_mut_ind => *;
    (apply/(fst tm_prf_freshnessP) || apply/(snd tm_prf_freshnessP));
    by apply/fin_inP.
Qed.


Lemma tm_prf_freshness_cofinite : (∀ (x : Tm)  {V} f, ℵ a : V ↓ f, a ♯ x) ∧
                                  (∀ (x : Prf) {V} f, ℵ a : V ↓ f, a ♯ x).
  apply tm_prf_mut_ind=> *; econstructor; apply tm_prf_freshness_from_fv.
Qed.


Lemma tm_prf_is_locally_closed_from_mi : (∀ (x : Tm),  tm_mi  x ≻ x) ∧
                                        (∀ (x : Prf), prf_mi x ≻ x).
  apply tm_prf_mut_ind=> *;
    (apply/(fst tm_prf_is_locally_closedP) || apply/(snd tm_prf_is_locally_closedP));
    rewrite /tm_is_locally_closed /prf_is_locally_closed //; lia.
Qed.

Lemma tm_prf_is_locally_closed_exists : (∀ (x : Tm),  ∃ (i : nat), i ≻ x) ∧
                                       (∀ (x : Prf), ∃ (i : nat), i ≻ x).
  apply tm_prf_mut_ind=> *; econstructor; apply tm_prf_is_locally_closed_from_mi.
Qed.

HB.instance Definition _ :=
  (isLN.Build free_var Tm
      tm_is_locally_closed
      (fst tm_prf_is_locally_closedP)
      tm_is_fresh
      (fst tm_prf_freshnessP)
      tm_fv
      (proj1 tm_prf_freshness_cofinite)
      (proj1 tm_prf_is_locally_closed_exists)).

HB.instance Definition _ :=
  (isLN.Build free_var Prf
      prf_is_locally_closed
      (snd tm_prf_is_locally_closedP)
      prf_is_fresh
      (snd tm_prf_freshnessP)
      prf_fv
      (proj2 tm_prf_freshness_cofinite)
      (proj2 tm_prf_is_locally_closed_exists)).



Reserved Notation "M [h| x ≔  X ]" (at level 5, x at level 0, left associativity).
Reserved Notation "M [h| x ≔= X ]" (at level 5, x at level 0, left associativity).
Reserved Notation "M [   x ≔  X ]" (at level 5, x at level 0, left associativity).
Reserved Notation "M [   x ≔= X ]" (at level 5, x at level 0, left associativity).

Fixpoint tm_hsubst (M : Tm) (v : free_var) (X : Tm) {struct M} : Tm :=
  match M with
  | ` s    => ` s
  | ♭ n    => ♭ n
  | x ^^ A =>
      if (annotated_box_unfinite A x) == v
      then X
      else x ^^ (A [h| v ≔ X ])
  | M ∙ N  => (M [h| v ≔ X ]) ∙ (N [h| v ≔ X ])
  | M ‼ H  => (M [h| v ≔ X ]) ‼ (H [h| v ≔= X ])
  | tm_binder b M N => tm_binder b (M [h| v ≔ X ]) (N [h| v ≔ X ])
 end where "M [h| v ≔ X ]" := (tm_hsubst M v X)
with prf_hsubst (H : Prf) (v : free_var) (X : Tm) : Prf :=
  match H with
  | ρ M    => ρ (M [h| v ≔ X ])
  | σ H    => σ (H [h| v ≔= X ])
  | β M    => β (M [h| v ≔ X ])
  | ι M    => ι (M [h| v ≔ X ])
  | H ． G => (H [h| v ≔= X ]) ． (G [h| v ≔= X ])
  | H ∙≡ G => (H [h| v ≔= X ]) ∙≡ (G [h| v ≔= X ])
  | prf_binder b H G => prf_binder b (H [h| v ≔= X ]) (G [h| v ≔= X ])
  end where "M [h| v ≔= X ]" := (prf_hsubst M v X).

Fixpoint tm_subst (M : Tm) (v : free_var) (X : Tm) : Tm :=
  match M with
  | ` s    => ` s
  | ♭ n    => ♭ n
  | x ^^ A => if (annotated_box_unfinite A x) == v then X else x ^^ A
  | M ∙ N  => (M [ v ≔ X ]) ∙ (N [ v ≔ X ])
  | M ‼ H  => (M [ v ≔ X ]) ‼ (H [ v ≔= X ])
  | tm_binder b M N => tm_binder b (M [ v ≔ X ]) (N [ v ≔ X ])
 end where "M [ v ≔ X ]" := (tm_subst M v X)
with prf_subst (H : Prf) (v : free_var) (X : Tm) : Prf :=
  match H with
  | ρ M    => ρ (M [ v ≔ X ])
  | σ H    => σ (H [ v ≔= X ])
  | β M    => β (M [ v ≔ X ])
  | ι M    => ι (M [ v ≔ X ])
  | H ． G => (H [ v ≔= X ]) ． (G [ v ≔= X ])
  | H ∙≡ G => (H [ v ≔= X ]) ∙≡ (G [ v ≔= X ])
  | prf_binder b H G => prf_binder b (H [ v ≔= X ]) (G [ v ≔= X ])
  end where "M [ v ≔= X ]" := (prf_subst M v X).


Lemma freshness_subst : (∀ M N x, x ♯ M → M [ x ≔ N ] = M) ∧ (∀ M N x, x ♯ M → M [ x ≔= N ] = M).
  rewrite /freshness /close. apply tm_prf_mut_ind.
  obvious. obvious.
  - obvious. revert_top. rewrite /free_var_as_tm /annotated_box_unfinite.
    repeat destruct_free_var. simpl. case_eqP.
    case_eqP. revert_top. revert_top. case=> *. by subst.
  - obvious; f_equal; eauto.
  - obvious; f_equal; eauto.
  - move=> /= *. simplify. revert_top. move=> Z. move: (idempotent_close_any 0 Z) => *.
    f_equal; eauto.
  - obvious; f_equal; eauto.
  - obvious; f_equal; eauto.
  - obvious; f_equal; eauto.
  - obvious; f_equal; eauto.
  - move=> /= *. simplify. revert_top.  move=> Z. move: (idempotent_close_any 0 Z) => *.
    f_equal; eauto.
  - obvious; f_equal; eauto.
  - obvious; f_equal; eauto.
Qed.

Lemma substitution : (∀ M N L x y, x ♯ L → x ≠ y → M [ x ≔  N ] [ y ≔  L ] = M [ y ≔  L ] [ x ≔  N [ y ≔ L ] ]) ∧
                     (∀ M N L x y, x ♯ L → x ≠ y → M [ x ≔= N ] [ y ≔= L ] = M [ y ≔= L ] [ x ≔= N [ y ≔ L ] ]) .
  apply tm_prf_mut_ind=> //= *; by [ repeat open_solve; rewrite (fst freshness_subst) | f_equal; eauto ].
Qed.


Notation "M ⟨ k ↜ x ≔ N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSF_scope.
Notation "M ⟨   ↜ x ≔ N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔ N ]) (at level 10, left associativity) : PTSF_scope.

Notation "M ⟨ k ↜ x ≔= N ⟩" := (M ⟨ k ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSF_scope.
Notation "M ⟨   ↜ x ≔= N ⟩" := (M ⟨ 0 ↜ x ⟩ [ x ≔= N ]) (at level 10, left associativity) : PTSF_scope.


Notation "'ℵ_' x : A , P" := (Cofinite (annotated_box_unfinite A) (fun x => P)) (at level 200, x name, A at level 200, right associativity) : PTSF_scope.
Reserved Notation "⊢ t : T"     (at level 80, t, T at level 30, no associativity).
Reserved Notation "⊢ H : M ≡ N" (at level 80, H, M, N at level 30, no associativity).

Inductive deriv_tm : Tm → Tm → Prop :=
  | deriv_tm_sort {s1 s2} : Ax s1 s2
                         (*---------------*)
                         → ⊢ ` s1 : ` s2

  | deriv_tm_fvar {x A s} : ⊢ A : ` s
                         (*---------------*)
                         → ⊢ x ^^ A : A

  | deriv_tm_pi   {A B s1 s2} : Rl s1 s2
                             →   ⊢ A : ` s1 →   (ℵ_ x : A, ⊢ B ⟨ ↜ x ⟩ : ` s2)
                             (*---------------------------------------------------*)
                             →          ⊢ Π A, B : ` s2

  | deriv_tm_lam {A B s M}  : (ℵ_ x : A, ⊢ M ⟨ ↜ x ⟩ : B ⟨ ↜ x ⟩) → ⊢ Π A, B : ` s
                           (*----------------------------------------------------------*)
                           →                    ⊢ λ A, M : Π A, B

  | deriv_tm_app {A B M N x } : ⊢ M : Π A, B →   ⊢ N : A → x ♯ B
                             (*------------------------------------*)
                             →    ⊢ M ∙ N : B ⟨ ↜ x ≔ N ⟩

  | deriv_tm_cast {A B M H s} : ⊢ M : A → ⊢ B : ` s → ⊢ H : A ≡ B
                             (*--------------------------------------*)
                             →             ⊢ M ‼ H : B

where "⊢ M : A" := (deriv_tm M A) : PTSF_scope

with deriv_prf : Prf → Tm → Tm → Prop :=
  | deriv_prf_refl {A B} :    ⊢ A : B
                        (*------------------*)
                        →  ⊢ ρ A : A ≡ A

  | deriv_prf_symm {H A B} :   ⊢ H : A ≡ B
                          (*------------------*)
                          →  ⊢ σ H : B ≡ A

  | deriv_prf_tran {H G A B C} :  ⊢ H : A ≡ B → ⊢ G : B ≡ C
                              (*-------------------------------*)
                              →       ⊢ H ．G : A ≡ C

  | deriv_prf_beta {M N A B x} :         ⊢ (λ A, M) ∙ N : B    →   x ♯ M
                              (*------------------------------------------------------*)
                              → ⊢ β ((λ A, M) ∙ N) : ((λ A, M) ∙ N) ≡ M ⟨ ↜ x ≔ N ⟩

  | deriv_prf_iota {M A B s H} :   ⊢ M : A →      ⊢ B : ` s →      ⊢ H : A ≡ B
                              (*---------------------------------------------------*)
                              →           ⊢ ι (M ‼ H) : M ≡ M ‼ H

  | deriv_prf_pi {A A' B B' s s' H G} :     ⊢ Π A, B : ` s →                ⊢ Π A', B' : ` s'
                                       →   ⊢ H : A ≡ A'   →     (ℵ_ x : A, ∀ y, y ♯ B' → ⊢ G : B ≡ B' ⟨ ↜ y ≔ x ‼ H ⟩)
                                      (*-----------------------------------------------------------------------------------*)
                                       →          ⊢ (Π≡ H, G) : (Π A , B) ≡ (Π A' , B')

  | deriv_prf_lam {A A' M M' B B' H G} :    ⊢ λ A, M : B →             ⊢ λ A', M' : B'
                                      →    ⊢ H : A ≡ A' →  (ℵ_ x : A, ∀ y, y ♯ M' → ⊢ G : M ≡ M' ⟨ ↜ y ≔ x ‼ H ⟩)
                                      (*-----------------------------------------------------------------*)
                                      →            ⊢ (λ≡ H, G) : (λ A , M) ≡ (λ A' , M')

   | deriv_prf_app {M M' N N' B B' H G} :      ⊢ M ∙ N : B →       ⊢ M' ∙ N' : B'
                                       →      ⊢ H : M ≡ M' →       ⊢ G : N ≡ N'
                                       (*-------------------------------------------------*)
                                       →         ⊢ H ∙≡ G : (M ∙ N) ≡ (M' ∙ N')
where "⊢ H : M ≡ N" := (deriv_prf H M N) : PTSF_scope.


Hint Constructors deriv_tm deriv_prf.

Scheme deriv_tm_mut_ind   := Induction for deriv_tm  Sort Prop
  with deriv_prf_mut_ind  := Induction for deriv_prf Sort Prop.

Combined Scheme deriv_tm_prf_mut_ind from deriv_tm_mut_ind, deriv_prf_mut_ind.

Check deriv_tm_prf_mut_ind.

(*
  | deriv_tm_pi   {A B s1 s2} : Rl s1 s2
                             →   ⊢ A : ` s1 →   (ℵ_ x : A, ⊢ B ⟨ ↜ x ⟩ : ` s2)
                             (*---------------------------------------------------*)
                             →          ⊢ Π A, B : ` s2
*)

Section deriv_ind.
  Variable (P : ∀ t t0 : Tm, ⊢ t : t0 → Prop) (P0 : ∀ (p : Prf) (t t0 : Tm), ⊢ p : t ≡ t0 → Prop).
  Hypothesis (P_sort : ∀ (s1 s2 : Sorts) (a : Ax s1 s2), @P ` s1 ` s2 (deriv_tm_sort a)).
  Hypothesis (P_fvar : ∀ (x : V) (A : Tm) (s : Sorts) (d : ⊢ A : ` s), @P A ` s d → @P (x ^^ A) A (deriv_tm_fvar d)).
  Hypothesis (P_pi   : ∀ (A B : Tm) (s1 s2 : Sorts) (r : Rl s1 s2) (d : ⊢ A : ` s1), @P A ` s1 d
                    → ∀ (ℵ₁ : fin free_var) (ℵ₂ : ∀ (x : V), annotated_box_unfinite A x ∉ ℵ₁ → ⊢ B ⟨ ↜ annotated_box_unfinite A x ⟩ : ` s2),
                          (∀ (x : V) (h : annotated_box_unfinite A x ∉ ℵ₁), @P (B ⟨ ↜ annotated_box_unfinite A x ⟩) ` s2 (ℵ₂ x h))
                    → @P (Π A, B) ` s2 (deriv_tm_pi r d (@cofinite_intro _ _ _ _ ℵ₁ ℵ₂))).
  Hypothesis (P_lam : (∀ (A B : Tm) (s : Sorts) (M : Tm),
                       ∀ (ℵ₁ : fin free_var) (ℵ₂ : ∀ (x : V), annotated_box_unfinite A x ∉ ℵ₁
                                                → ⊢ M ⟨ ↜ annotated_box_unfinite A  x ⟩ : B ⟨ ↜ annotated_box_unfinite A x ⟩),
                         (∀ (x : V) (h : annotated_box_unfinite A x ∉ ℵ₁), @P (M ⟨ ↜ annotated_box_unfinite A  x ⟩) (B ⟨ ↜ annotated_box_unfinite A x ⟩) (ℵ₂ x h)) →
                       ∀ (d : ⊢ Π A, B : ` s),
                          @P (Π A, B) ` s d → @P (λ A, M) (Π A, B) (deriv_tm_lam (@cofinite_intro _ _ _ _ ℵ₁ ℵ₂) d))).
  Hypothesis (P_app : (∀ (A B M N : Tm) (x : free_var) (d : ⊢ M : Π A, B), @P M (Π A, B) d → ∀ d0 : ⊢ N : A, @P N A d0 → ∀ f : x ♯ B, @P (M ∙ N) (B ⟨  ↜ x ≔ N ⟩) (deriv_tm_app d d0 f))).
  Hypothesis (P_cast : ∀ (A B M : Tm) (H : Prf) (s : Sorts) (d : ⊢ M : A), @P M A d → ∀ d0 : ⊢ B : ` s, @P B ` s d0 → ∀ d1 : ⊢ H : A ≡ B, @P0 H A B d1 → @P (M ‼ H) B (deriv_tm_cast d d0 d1)).
  Hypothesis (P0_refl : ∀ (A B : Tm) (d : ⊢ A : B), @P A B d → @P0 ρ A A A (deriv_prf_refl d)).
  Hypothesis (P0_symm : ∀ (H : Prf) (A B : Tm) (d : ⊢ H : A ≡ B), @P0 H A B d → @P0 σ H B A (deriv_prf_symm d)).
  Hypothesis (P0_tran : ∀ (H G : Prf) (A B C : Tm) (d : ⊢ H : A ≡ B), @P0 H A B d → ∀ d0 : ⊢ G : B ≡ C, @P0 G B C d0 → @P0 (H ． G) A C (deriv_prf_tran d d0)).
  Hypothesis (P0_beta : (∀ (M N A B : Tm) (x : free_var) (d : ⊢ (λ A, M) ∙ N : B),
                              @P ((λ A, M) ∙ N) B d
                              → ∀ f : x ♯ M, @P0 β ((λ A, M) ∙ N) ((λ A, M) ∙ N) (M ⟨  ↜ x ≔ N ⟩) (deriv_prf_beta d f))).
  Hypothesis (P0_iota : ∀ (M A B : Tm) (s : Sorts) (H : Prf) (d : ⊢ M : A), @P M A d → ∀ d0 : ⊢ B : ` s, @P B ` s d0 → ∀ d1 : ⊢ H : A ≡ B, @P0 H A B d1 → @P0 ι (M ‼ H) M (M ‼ H) (deriv_prf_iota d d0 d1)).
  Hypothesis (P0_pi   : (∀ (A A' B B' : Tm) (s s' : Sorts) (H G : Prf) (d : ⊢ Π A, B : ` s),
                                  @P (Π A, B) ` s d
                                  → ∀ d0 : ⊢ Π A', B' : ` s',
                                      @P (Π A', B') ` s' d0
                                      → ∀ d1 : ⊢ H : A ≡ A',
                                          @P0 H A A' d1
                                          → ∀ (ℵ₁ : fin free_var) (ℵ₂ : ∀ (x : V), annotated_box_unfinite A x ∉ ℵ₁ → ∀ y : free_var, y ♯ B' → ⊢ G : B ≡ B' ⟨  ↜ y ≔ (annotated_box_unfinite A x) ‼ H ⟩),
                                                (∀ (x : V) (h : annotated_box_unfinite A x ∉ ℵ₁) (y : free_var) (h' : y ♯ B'), @P0 G B (B' ⟨  ↜ y ≔ (annotated_box_unfinite A x) ‼ H ⟩) (ℵ₂ x h y h'))
                                          → @P0 (Π≡ H, G) (Π A, B) (Π A', B') (deriv_prf_pi d d0 d1 (@cofinite_intro _ _ _ _ ℵ₁ ℵ₂)))).
  Hypothesis (P0_lam  : (∀ (A A' M M' B B' : Tm) (H G : Prf) (d : ⊢ λ A, M : B),
                                    @P (λ A, M) B d
                                    → ∀ d0 : ⊢ λ A', M' : B',
                                        @P (λ A', M') B' d0
                                        → ∀ d1 : ⊢ H : A ≡ A',
                                            @P0 H A A' d1
                                          → ∀ (ℵ₁ : fin free_var) (ℵ₂ : ∀ (x : V), annotated_box_unfinite A x ∉ ℵ₁ → ∀ y : free_var, y ♯ M' → ⊢ G : M ≡ M' ⟨  ↜ y ≔ (annotated_box_unfinite A x) ‼ H ⟩),
                                                (∀ (x : V) (h : annotated_box_unfinite A x ∉ ℵ₁) (y : free_var) (h' : y ♯ M'), @P0 G M (M' ⟨  ↜ y ≔ (annotated_box_unfinite A x) ‼ H ⟩) (ℵ₂ x h y h'))
                                             → @P0 (λ≡ H, G) (λ A, M) (λ A', M') (deriv_prf_lam d d0 d1 (@cofinite_intro _ _ _ _ ℵ₁ ℵ₂)))).
  Hypothesis (P0_app  : ∀ (M M' N N' B B' : Tm) (H G : Prf) (d : ⊢ M ∙ N : B), @P (M ∙ N) B d → ∀ d0 : ⊢ M' ∙ N' : B', @P (M' ∙ N') B' d0 → ∀ d1 : ⊢ H : M ≡ M', @P0 H M M' d1 → ∀ d2 : ⊢ G : N ≡ N', @P0 G N N' d2 → @P0 (H ∙≡ G) (M ∙ N) (M' ∙ N') (deriv_prf_app d d0 d1 d2)).

  Equations deriv_tm_cust_ind (M A : Tm) (d : ⊢ M : A): P d :=
  { deriv_tm_cust_ind (deriv_tm_sort a) := P_sort _
  ; deriv_tm_cust_ind (deriv_tm_fvar H) := P_fvar _ (deriv_tm_cust_ind H)
  ; deriv_tm_cust_ind (deriv_tm_pi R H1 (cofinite_intro ℵ₂)) := P_pi R (deriv_tm_cust_ind H1) _
  ; deriv_tm_cust_ind (deriv_tm_lam (cofinite_intro ℵ₂) H2) := P_lam _ (deriv_tm_cust_ind H2)
  ; deriv_tm_cust_ind (deriv_tm_app H1 H2 H3) := P_app _ _ _
  ; deriv_tm_cust_ind (deriv_tm_cast H1 H2 H3) := P_cast (deriv_tm_cust_ind H1) (deriv_tm_cust_ind H2) (deriv_prf_cust_ind H3)
  }
  where deriv_prf_cust_ind (H : Prf) (A B : Tm) (d : ⊢ H : A ≡ B): P0 d :=
  { deriv_prf_cust_ind (deriv_prf_refl H1) := P0_refl (deriv_tm_cust_ind H1)
  ; deriv_prf_cust_ind (deriv_prf_symm H1 ) := P0_symm (deriv_prf_cust_ind H1)
  ; deriv_prf_cust_ind (deriv_prf_tran H1 H2 ) := P0_tran (deriv_prf_cust_ind _) (deriv_prf_cust_ind H2)
  ; deriv_prf_cust_ind (deriv_prf_beta H1 H2 ) := P0_beta _ _
  ; deriv_prf_cust_ind (deriv_prf_iota H1 H2 H3 ) := P0_iota _ _ _
  ; deriv_prf_cust_ind (deriv_prf_pi H1 H2 H3 (cofinite_intro ℵ₂)) := P0_pi _ _ _ _
  ; deriv_prf_cust_ind (deriv_prf_lam H1 H2 H3 (cofinite_intro ℵ₂)) := P0_lam _ _ _ _
  ; deriv_prf_cust_ind (deriv_prf_app H1 H2 H3 H4) := P0_app _ _ _ _
  }.

  Definition deriv_tm_prf_cust_ind : (∀ (M A : Tm) (d : ⊢ M : A), P d) ∧ (∀ (H : Prf) (A B : Tm) (d : ⊢ H : A ≡ B), P0 d) := (conj deriv_tm_cust_ind deriv_prf_cust_ind).
End deriv_ind.


Hint Resolve lc_implies_is_locally_closed local_closedness_implies_lc : core.

(* TODO Move to LN *)
Lemma local_closedness_incremented_by_open {A : Generative.type} {X : LN.type A} i j (a : A) (x : X)  : a ♯ x → j <= i → i ≻ x ⟨ j ↜ a ⟩ → i.+1 ≻ x.
  move=> ? ? p k ?.
  have: i <= k. lia. move=> Q.
  exists (choose_new {{ a }}).
  move: (@local_closedness_idempotent_open A X _ _ (choose_new {{ a }}) _ p Q).
  rewrite open_comm; try lia.
  apply/freshness_open_injective; eauto.
  apply freshness_preserved_by_open; eauto.
  symmetry. apply choose_singleton.
Qed.


Lemma typeable_local_closure : (∀ M A  , ⊢ M : A     → 0 ≻ M) ∧
                               (∀ H A B, ⊢ H : A ≡ B → 0 ≻ H).
  apply deriv_tm_prf_cust_ind; obvious; apply lc_implies_is_locally_closed; obvious; apply local_closedness_implies_lc; obvious.
  give (choose_annotated_box A ℵ₁).
  give (@unfinite_annotated_box _ _ A ℵ₁).
  Check local_closedness_incremented_by_open.


  move=> H1.
  move: (H0 _ H1).


 (apply/(fst tm_prf_is_locally_closedP) || apply/(snd tm_prf_is_locally_closedP)); obvious.
  rewrite /tm_is_locally_closed. simpl.
