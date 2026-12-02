Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import Utf8.

From ZTactics Require Import Generic.
Require Import Finite Unfinite.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.
From Equations Require Import Equations.

HB.mixin Record isOC (A : Type) (X : Type) :=
  { open  : nat → A → X → X
  ; close : nat → A → X → X

  ; open_idempotent     : ∀ X i   a b, open  i a (open  i b X) = open  i b X
  ; close_idempotent    : ∀ X i j a  , close i a (close j a X) = close j a X

  ; open_close_is_close : ∀ X i   a  , close i a (open  i a X) = close i a X
  ; close_open_is_open  : ∀ X i   a  , open  i a (close i a X) = open  i a X

  ; open_comm           : ∀ X i j a b, i ≠ j
                                 → open  i a (open  j b X) = open j b (open i a X)
  ; close_comm          : ∀ X i j a b, a ≠ b
                                 → close i a (close j b X) = close j b (close i a X)
  ; open_close_comm     : ∀ X i j a b, i ≠ j → a ≠ b
                                 → open i a (close j b X) = close j b (open i a X)

  ; open_double_perm    : ∀ X i j a b, open  i b (close i a (open  j b X)) = open  j b (close j a (open  i a X))
  ; close_double_perm   : ∀ X i j a b, close j a (open  i a (close j b X)) = close j b (open  i b (close i a X))
  }.

HB.structure Definition OC (A : Type) := { X of isOC A X }.

Notation "M ⟨ k ↜ x ⟩" := (@open _ _  k x M) (at level 10, left associativity).
Notation "M ⟨ k ↝ x ⟩" := (@close _ _ k x M) (at level 10, left associativity).
Notation "M ⟨ ↝ x ⟩"   := (close 0 x M) (at level 10, left associativity).
Notation "M ⟨ ↜ x ⟩"   := (open  0 x M) (at level 10, left associativity).

Definition OC_db :=
  (@open_idempotent, @close_idempotent, @open_close_is_close, @close_open_is_open,
   @open_comm, @close_comm, @open_close_comm, @open_double_perm, @close_double_perm).

(**************************************** PROPERTIES ****************************************)

Section Theory.
  Context (A : Type).
  Variable X : OC.type A.
  Implicit Type (a : A) (x : X).

  Lemma idempotent_close_any j i a x : x ⟨ i ↝ a ⟩ = x → x ⟨ j ↝ a ⟩ = x.
    intro. crw by apply OC_db.
  Qed.

  Hint Resolve idempotent_close_any : core.

  Definition freshness a x := (x ⟨ ↝ a ⟩ = x).

  Hint Unfold freshness : core.

  Notation "x ♯ M" := (freshness x M) (at level 69).

  Lemma freshness_idempotent_close i a x : a ♯ x → x ⟨ i ↝ a ⟩ = x.
    exact: idempotent_close_any.
  Qed.

  Lemma idempotent_close_freshness i a x : x ⟨ i ↝ a ⟩ = x → a ♯ x.
    exact: idempotent_close_any.
  Qed.

  Corollary freshness_idempotent_open_close i a x : a ♯ x → x ⟨ i ↜ a ⟩ ⟨ i ↝ a ⟩ = x.
     rewrite OC_db. eauto.
  Qed.

  Lemma freshness_open_injective i a x y : a ♯ x → a ♯ y → x ⟨ i ↜ a ⟩ = y ⟨ i ↜ a ⟩ → x = y.
    move=> ? ?. move/(congr1 (fun x => x ⟨ i ↝ a ⟩)). do 2 rewrite freshness_idempotent_open_close //.
  Qed.

  Definition local_closedness i x := (∀ j, i <= j → ∃ a, x ⟨ j ↜ a ⟩ = x).

  Hint Unfold local_closedness : core.

  Notation "i ≻ x" := (local_closedness i x) (at level 69).

  Lemma local_closedness_weaken i j x : i <= j → i ≻ x → j ≻ x.
    intros=> ? ?.  use_hypothesis; lia.
  Qed.

  Lemma idempotent_open_renaming i a b x : x ⟨ i ↜ a ⟩ = x → x ⟨ i ↜ b ⟩ = x.
    intros; crw by apply OC_db.
  Qed.

  Lemma local_closedness_idempotent_open i j a x : i ≻ x → i <= j → x ⟨ j ↜ a ⟩ = x.
    move=> E /E => [[]] *; eapply idempotent_open_renaming; obvious.
  Qed.

  Corollary local_closedness_idempotent_close_open i a x : i ≻ x → x ⟨ i ↝ a ⟩ ⟨ i ↜ a ⟩ = x.
    move=> E. bind* (leqnn i). inst.
    rewrite OC_db.
    eapply local_closedness_idempotent_open; eauto.
  Qed.

  Lemma local_closedness_close_injective {i a} {x y} : i ≻ x → i ≻ y → x ⟨ i ↝ a ⟩ = y ⟨ i ↝ a ⟩ → x = y.
    move=> ? ?. move/(congr1 (fun x => x ⟨ i ↜ a ⟩)). do 2 rewrite local_closedness_idempotent_close_open //.
  Qed.

  Lemma freshness_preserved_by_open i b a x : a ♯ x → a ≠ b → a ♯ x ⟨ i ↜ b ⟩.
    move=> ? ?. apply idempotent_close_freshness with (i := 1 + i).
    rewrite -open_close_comm; eauto.
    rewrite freshness_idempotent_close; eauto.
  Qed.

  Lemma local_closedness_preserved_by_open i a j x : j ≻ x → j ≻ x ⟨ i ↜ a ⟩.
    move=> p k ?. case_eqp on k i; exists a.
    - by rewrite OC_db.
    - rewrite open_comm; obvious.
      rewrite (local_closedness_idempotent_open _ p); obvious.
  Qed.

  Lemma local_closedness_decremented_by_open i a x : i.+1 ≻ x → i ≻ x ⟨ i ↜ a ⟩.
    move=> p j ?. case_eqp on j i; exists a;
      rewrite OC_db; eauto;
      rewrite (local_closedness_idempotent_open _ p); eauto; lia.
  Qed.

  Lemma local_closedness_any_close_open a b i j x : i ≻ x → j ≻ x → x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩ = x ⟨ j ↝ a ⟩ ⟨ j ↜ b ⟩.
    move=> *.
    rewrite -{1}(@local_closedness_idempotent_open j j b x); eauto.
    rewrite open_double_perm.
    rewrite (@local_closedness_idempotent_open i i); eauto.
  Qed.

  Lemma freshness_any_open_close i j {a b x} : a ♯ x → b ♯ x → x ⟨ i ↜ a ⟩ ⟨ j ↝ a ⟩ = x ⟨ i ↜ b ⟩ ⟨ j ↝ b ⟩.
    move=> p q.
    rewrite -{1}(freshness_idempotent_close j q).
    rewrite close_double_perm.
    by rewrite (freshness_idempotent_close _ p).
  Qed.
End Theory.

Notation "x ♯ M" := (freshness x M)        (at level 69).
Notation "i ≻ x" := (local_closedness i x) (at level 69).

Hint Unfold freshness local_closedness : core.

Hint Resolve
  idempotent_close_any freshness_idempotent_close idempotent_close_freshness
  local_closedness_weaken idempotent_open_renaming local_closedness_idempotent_open : core.

Lemma freshness_preserved_by_close {A : eqType} {X : OC.type A} i (a b : A) (x : X) : a ♯ x → a ♯ x ⟨ i ↝ b ⟩.
  case_eqp on a b; autounfold; rewrite OC_db; obvious.
Qed.

Definition supports {V A} {X : OC.type A} (f : V → A) (S : fin A) (x : X) :=
  ∀ {v}, f v ∉ S → f v ♯ x.

Section Support.
  Context (A V : eqType) {f : V → A} (inj : ∀ m n, f m = f n → m = n).
  Variable X : OC.type A.
  Implicit Type (f : V → A) (a : A) (x : X).

  Lemma supports_open {i S v x} : supports f S x → supports f (S ∪ {{ f v }}) (x ⟨ i ↜ f v ⟩).
    rewrite/supports. move=> H1 v' H2. split_not_in_union.
    have: (x ⟨ i ↜ f v ⟩ ⟨ i + 1 ↝ f v' ⟩ = x ⟨ i ↜ f v ⟩).
      rewrite -open_close_comm; immediate.
      inst. by rewrite (freshness_idempotent_close (i + 1) H3).
      move/inj. subst_top. done.
    exact/idempotent_close_any.
  Qed.

  Lemma supports_close {i S v x} : supports f S x → supports f (S ∸ {{ f v }}) (x ⟨ i ↝ f v ⟩).
     rewrite /supports /freshness. move=> H1 v' H2.
     case_eqp on (f v) (f v').
     - do 2 revert_top. move/inj. subst_top. intros _. by rewrite OC_db.
     - rewrite OC_db; eauto. rewrite H1; eauto.
       move=> ?. apply H2, fin_in_and_not_implies_diff; split; eauto=> ?. simplify using (@fin_in A). revert_top=> /inj. subst_top. done.
  Qed.
End Support.

(*
Section LC_Increment.
  Context (A : Unfinite.type).
  Variable X : OC.type A.
  Implicit Type (a : A) (x : X).

  Lemma local_closedness_incremented_by_open i j a x : a ♯ x → j <= i → i ≻ x ⟨ j ↜ a ⟩ → i + 1 ≻ x.
    move=> ? ? p k ?.
    have: i <= k. lia. move=> Q.
    exists (choose_new {{ a }}).
    eapply freshness_preserved_by_open.
    move: (@local_closedness_idempotent_open A X _ _ (choose_new {{ a }}) _ p Q).
    rewrite open_comm; try lia.
    apply/freshness_open_injective; eauto.
    apply freshness_preserved_by_open; eauto.
    symmetry. apply choose_singleton.
  Qed.

  Lemma local_closedness_max_by_close `{NonSubsingleton A} i a {j x} : j ≻ x → maxn j (i + 1) ≻ x ⟨ i ↝ a ⟩.
    move=> p k ?. give (non_subsingleton a) => [[b ?] _].
    exists b.
    rewrite close_open_comm; obvious.
    erewrite local_closedness_idempotent_open; obvious; lia.
  Qed.
End LC_Increment.


Section MORPHISM.
  Context {X X' : Type} {A A' : Type} `(_ : OC A X) `(_ : OC A' X').

  Class OCHom (F : A → A') (G : X → X') :=
    { hom_open  : ∀ {i a} X, G (X ⟨ i ↜ a ⟩) = (G X) ⟨ i ↜ F a ⟩
    ; hom_close : ∀ {i a} X, G (X ⟨ i ↝ a ⟩) = (G X) ⟨ i ↜ F a ⟩
    }.
End MORPHISM.
*)
(*
Record Array (A : Type): Type :=
  { length : nat
  ; index  : ∀ {n}, n < length → A
  }.

Arguments length {A}.
Arguments index  {A} a n H.

Record Sig : Type :=
  { Ops   : Set
  ; Arity : Ops → Array nat
  }.

Definition sig_action (Σ : Sig) (X : Type): Type :=
  { c : Ops Σ & ∀ n, n < (length (Arity Σ c)) → X }.

Program Instance OC_sig_action {Σ : Sig} {A X : Type} `{OC A X}: OC A (sig_action Σ X) :=
  {| open  := fun i a x => let (c, t) := x in existT _ c (fun k _ => (t k _) ⟨ i + index (Arity Σ c) k _ ↜ a ⟩)
   ; close := fun i a x => let (c, t) := x in existT _ c (fun k _ => (t k _) ⟨ i + index (Arity Σ c) k _ ↝ a ⟩) |}.

Inductive FTm (Σ : Sig) (A : Type) (X : Type) : Type :=
  | ftm_var : NA A → FTm Σ A X
  | ftm_op  : sig_action Σ (FTm Σ A X) → FTm Σ A X.

Arguments ftm_var {Σ} {A} {X}.
Arguments ftm_op  {Σ} {A} {X}.

Program Fixpoint open_ftm {Σ : Sig} {A : eqType} {X : Type} (i : nat) (n : A) (x : FTm Σ A X): FTm Σ A X :=
  match x with
  | ftm_var v      => ftm_var (v ⟨ i ↜ n ⟩)
  | ftm_op (existT c ts) => ftm_op (existT _ c (fun k _ => open_ftm (i + index (Arity Σ c) k _) n (ts k _)))
  end .

Program Fixpoint close_ftm {Σ : Sig} {A : eqType} {X : Type} (i : nat) (n : A) (x : FTm Σ A X): FTm Σ A X :=
  match x with
  | ftm_var v      => ftm_var (v ⟨ i ↝ n ⟩)
  | ftm_op (existT c ts) => ftm_op (existT _ c (fun k _ => close_ftm (i + index (Arity Σ c) k _) n (ts k _)))
  end .

Program Instance OC_FTm {Σ : Sig} {A : eqType} {X : Type} : OC A (FTm Σ A X) :=
  {| open := open_ftm ; close := close_ftm |}.


OCHom

     Trm Σ A → X [ OC A X ]
[ OC A X ] X → Trm Σ


Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite open_idempotent.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite close_idempotent.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite open_close_is_close.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite close_open_is_open.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  rewrite open_comm. done.
  case. move/eqP. rewrite eqn_add2r. move/eqP. done.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite close_comm.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  rewrite close_open_comm; eauto. case. move/eqP. rewrite eqn_add2r. move/eqP. done.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite open_double_perm.
Qed.
Next Obligation.
  destruct X0. f_equal. apply/functional_extensionality_dep => *. apply/functional_extensionality_dep => *.
  by rewrite close_double_perm.
Qed.

Inductive NA (A : Type) : Type :=
  | na_index : nat → NA A
  | na_atom  : A → NA A.

Arguments na_index {A}.
Arguments na_atom  {A}.

Definition NA_eq {A : eqType} (x y : NA A): bool :=
  match x, y with
  | na_index x, na_index y | na_atom x, na_atom y => x == y
  | _, _ => false
  end.

Lemma NA_eqP {A} : Equality.axiom (@NA_eq A).
  case=> x [] y /=; by [ right | apply: (iffP eqP)=> [->|[->]]].
Qed.

HB.instance Definition _ {A : eqType} := hasDecEq.Build (NA A)%type (@NA_eqP A).

Definition na_open {A : eqType} (i : nat) (a : A) (s : NA A) : NA A :=
  match s with
  | na_index j => if i == j then na_atom a else na_index j
  | na_atom  b => na_atom b
  end.

Definition na_close {A : eqType} (i : nat) (a : A) (s : NA A) : NA A :=
  match s with
  | na_index j => na_index j
  | na_atom  b => if a == b then na_index i else na_atom b
  end.

Ltac burn_eq :=
  let E := fresh "E" in
  (rw || case E: _ / eqP => //=; repeat rewrite eq_refl //=); obvious.

Program Instance OC_NA {A : eqType} : OC A (NA A) := {| open := na_open ; close := na_close |}.
Solve All Obligations with (intros; match goal with | [ X : NA _ |- _ ] => case: X => //= *; repeat burn_eq end).

Program Instance OC_prod {X Y : Type} {A} `{OC A X} `{OC A Y} : OC A (X * Y) :=
  {| open  := fun i a p => (fst p ⟨ i ↜ a ⟩ , snd p ⟨ i ↜ a ⟩)
   ; close := fun i a p => (fst p ⟨ i ↝ a ⟩ , snd p ⟨ i ↝ a ⟩)
   |}.
Obligation 8. repeat rewrite open_double_perm; obvious. Qed.
Obligation 9. repeat rewrite close_double_perm; obvious. Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.
Next Obligation. (intros; f_equal; do 2? rewrite OC_db; obvious). Qed.


*)
