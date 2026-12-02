Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Require Import Utf8.

From ZTactics Require Import Generic.
Require Import Finite Unfinite OCSet.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.

HB.mixin Record isLN A X of OC A X :=
  { is_locally_closed   : nat → X → bool
  ; locally_closednessP  : ∀ (x : X) (i : nat), reflect (i ≻ x) (is_locally_closed i x)

  ; is_fresh          : A → X → bool
  ; freshP            : ∀ (x : X) (a : A), reflect (a ♯ x) (is_fresh a x)

  ; freshness_support : X → fin A

  ; freshness_cofinite : ∀ (x : X) {V} (f : V → A), supports f (freshness_support x) x
  ; local_closedness_exists : ∀ (x : X), { i : nat | i ≻ x }
  }.

HB.structure Definition LN (A : Type) := { X of isLN A X & }.

Section RENAMING.
  Context {A : Type}.
  Context {X : LN.type A}.
  Implicit Type (a b : A) (x : X).

  Definition renaming x a b :=
    let i := projT1 (local_closedness_exists x) in
    x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩.

  Notation "x ⟨ a ↦ b ⟩" := (renaming x a b) (at level 10, left associativity).

(*
  Definition renumbering (x : X) (i j : nat) :=
    let a := unfinite_new (ℵ₁ (unfinite_support x)) in
    x ⟨ i ↜ a ⟩ ⟨ j ↝ a ⟩.

  Notation "x ⟨ i ↤ j ⟩" := (renumbering x i j) (at level 10, left associativity).
*)

  Lemma rename_unfold a b {x i} : i ≻ x → x ⟨ a ↦ b ⟩ = x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩.
    move=> p. apply local_closedness_any_close_open.
    exact: projT2 (local_closedness_exists x). done.
  Qed.

  Lemma rename_preserves_local_closedness a b {i x} : ∀ c, c ≠ a → i ≻ x → i ≻ x ⟨ a ↦ b ⟩.
    move=> ? ? p j ?.
    have: 1 + j ≻ x. apply (local_closedness_weaken (i:=i)); by try lia.
    move/rename_unfold => E. rewrite {1}E.
    move=> *.
    econstructor.
    rewrite open_comm; try lia.
    rewrite open_close_comm; eauto.
    rewrite (local_closedness_idempotent_open _ p); obvious.
  Qed.

  Definition multi_renaming_fold (s : fin A) (f : ∀ v, v ∈ s → A): X → X.
    induction s=> acc.
    - exact: acc.
    - given A as b by (apply (f a); eauto).
      exact: (acc ⟨ a ↦ b ⟩).
    - have acc': X. apply IHs1. eauto. exact: acc.
      have acc'': X. apply IHs2. eauto. exact: acc'.
      exact: acc''.
  Defined.

  Definition multi_renaming (x : X) (f : ∀ v, v ∈ (freshness_support x) → A): X :=
    multi_renaming_fold (freshness_support x) f x.

(*
  Lemma renumber_unfold i j {a x} : a ♯ x → x ⟨ i ↤ j ⟩ = x ⟨ i ↜ a ⟩ ⟨ j ↝ a ⟩.
    move=> p. apply freshness_any_open_close => //.
    apply (unfinite_support x), unfinite.
  Qed.

  Lemma local_closedness_idempotent_renumber j {i x} : i ≻ x → x ⟨ i ↤ j ⟩ = x.
    move=> p. unfold renumbering.
    erewrite (local_closedness_idempotent_open); eauto.
    rewrite freshness_idempotent_close; eauto.
    apply unfinite_support, unfinite.
  Qed.

  Lemma renumber_preserves_local_closedness i {j k x} : k ≻ x → k > j → k ≻ x ⟨ i ↤ j ⟩.
    move=> p q. have: maxn k (j + 1) <= k. lia. move/local_closedness_weaken. apply.
    have: k ≻ x ⟨ i ↜ unfinite_new (ℵ₁ (unfinite_support x)) ⟩. exact: local_closedness_preserved_by_open.
    move=> Z.
    by apply/local_closedness_max_by_close.
  Qed.
*)

End RENAMING.

Notation "x ⟨ a ↦ b ⟩" := (renaming x a b) (at level 10, left associativity).
(* Notation "x ⟨ i ↤ j ⟩" := (renumbering x i j) (at level 10, left associativity). *)
