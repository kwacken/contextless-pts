Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Require Import Utf8.
From mathcomp Require Import seq ssreflect ssrbool eqtype.

From ZTactics Require Import Generic.

Inductive fin (A : Type) : Type :=
  | fin_empty     : fin A
  | fin_singleton : A → fin A
  | fin_union     : fin A → fin A → fin A.

Arguments fin_empty     {A}.
Arguments fin_singleton {A}.
Arguments fin_union     {A}.

Notation "{}"       := (fin_empty).
Notation "{{ x }}"  := (fin_singleton x).
Notation "E ∪ F"    := (fin_union E F)  (at level 68, left associativity).

Fixpoint fin_map {A B} (f : A → B) (s : fin A): fin B :=
  match s with
  | {} => {}
  | {{ x }} => {{ f x }}
  | s ∪ t  => fin_map f s ∪ fin_map f t
  end.

Inductive fin_in {A : Type} (a : A) : fin A → Prop :=
  | fin_in_singleton : fin_in a {{ a }}
  | fin_in_unionₗ    : ∀ {xs ys}, fin_in a xs → fin_in a (xs ∪ ys)
  | fin_in_unionᵣ    : ∀ {xs ys}, fin_in a ys → fin_in a (xs ∪ ys).

Arguments fin_in_singleton {A} {a}.
Arguments fin_in_unionₗ    {A} {a} {xs} ys.
Arguments fin_in_unionᵣ    {A} {a}  xs {ys}.

Notation "x ∈ E"    := (fin_in x E)     (at level 69).
Notation "x ∉ E"    := (¬ (fin_in x E)) (at level 69).

Hint Constructors fin fin_in : core.

Lemma fin_in_map {A B} (f : A → B) a xs : a ∈ xs → f a ∈ fin_map f xs.
  elim; obvious.
Qed.

Lemma fin_in_union {A} (a : A) xs ys : (a ∈ xs ∨ a ∈ ys) ↔ a ∈ xs ∪ ys.
  split; [ move=> [] | move=> H; inversion H ]; obvious.
Qed.

Fixpoint fin_inb {A : eqType} (a : A) (s : fin A): bool :=
  match s with
  | {}      => false
  | {{ x }} => a == x
  | s ∪ t   => fin_inb a s || fin_inb a t
  end.

Notation "x ∈? E"    := (fin_inb x E)     (at level 69).
Notation "x ∉? E"    := (~ (fin_inb x E)) (at level 69).

Lemma fin_inP {A : eqType} (a : A) (s : fin A): reflect (a ∈ s) (a ∈? s).
  elim: s => /= *.
  - econstructor; crush_ false (fin_in (A:=A)).
  - apply/(iffP eqP); crush_ false (fin_in (A:=A)).
  - apply/equivP; last apply fin_in_union. by apply/orPP.
Qed.
