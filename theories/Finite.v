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

Ltac gather_fin_with F :=
  let rec gather V :=
    match goal with
    | H: ?S |- _ =>
        let FH := constr:(F H) in
        match V with
        | {} => gather FH
        | context [FH] => fail 1
        | _ => gather (V ∪ FH)
        end
    | _ => V
    end in
  lazymatch type of F with
  | _ → fin ?X => let L := gather ({} : fin X) in eval simpl in L
  end.

Lemma fin_in_map {A B} (f : A → B) a xs : a ∈ xs → f a ∈ fin_map f xs.
  elim; obvious.
Qed.

Lemma fin_not_in_map {A B} (f : A → B) a xs : f a ∉ fin_map f xs → a ∉ xs.
  move=> H ?. by apply H, fin_in_map.
Qed.

Hint Resolve fin_map fin_in_map : core.

Lemma fin_in_union {A} (a : A) xs ys : (a ∈ xs ∨ a ∈ ys) ↔ a ∈ xs ∪ ys.
  split; obvious using @fin_in.
Qed.

Lemma fin_not_in_unionₗ {A} : ∀ (S T : fin A) x, x ∉ S ∪ T → x ∉ S. crush. Qed.
Lemma fin_not_in_unionᵣ {A} : ∀ (S T : fin A) x, x ∉ S ∪ T → x ∉ T. crush. Qed.

Ltac split_not_in_union :=
  match goal with
  | H : ?X ∉ ?Y ∪ ?Z |- _ =>
          let H1 := fresh "H" in
          let H2 := fresh "H" in
          (given (X ∉ Y) by (eapply fin_not_in_unionₗ; eauto)) => H1;
          (given (X ∉ Z) by (eapply fin_not_in_unionᵣ; eauto)) => H2;
          clear H
  | H : ?X ∉ ?Y  |- _   => fail 1
  | _ => fail 1
  end.

Ltac split_not_in_unions := repeat split_not_in_union.

Fixpoint fin_inb {A : eqType} (a : A) (s : fin A): bool :=
  match s with
  | {}      => false
  | {{ x }} => a == x
  | s ∪ t   => fin_inb a s || fin_inb a t
  end.

Notation "x ∈? E"    := (fin_inb x E)     (at level 69).
Notation "x ∉? E"    := (~ (fin_inb x E)) (at level 69).

Lemma fin_inP {A : eqType} (a : A) (s : fin A): reflect (a ∈ s) (a ∈? s).
  elim: s => /= *; [ econstructor | case E : _ / (@eqP _ a _); econstructor | eapply equivP; first eapply orPP ]; obvious using (@fin_in).
Qed.

Definition fin_sub {A} (S T : fin A) := ∀ a, a ∈ S → a ∈ T.
Hint Unfold fin_sub : core.

Notation "S ⊆ T"  := (fin_sub S T)                   (at level 69).
Notation "S ⇔ T" := ((fin_sub S T) ∧ (fin_sub T S)) (at level 69).

Fixpoint fin_diff {A : eqType} (s : fin A) (t : fin A): fin A :=
  match s with
  | {} => {}
  | {{ x }} => if x ∈? t then {} else {{ x }}
  | s ∪ s' => fin_diff s t ∪ fin_diff s' t
  end.

Notation "E ∸ F"    := (fin_diff E F)  (at level 67, left associativity).

Lemma fin_diff_implies_in_and_not {A : eqType} : ∀ s t (a : A), a ∈ s ∸ t → a ∈ s ∧ a ∉ t.
  elim; obvious; do 2 revert_top.
  - intro. simplify using (@fin_in A).
  - by case E: _ / (@fin_inP A) => //= *; simplify using (@fin_in A).
  - by case E: _ / (@fin_inP A) => //= *; revert_top; simplify using (@fin_in A).
  - move=> ? /fin_in_union [|] *; apply fin_in_union; crush.
  - move/fin_in_union => [|] H1; crush.
Qed.

Lemma fin_in_and_not_implies_diff {A : eqType} : ∀ s t (a : A), a ∈ s ∧ a ∉ t → a ∈ s ∸ t.
  elim; obvious; revert_top; simplify using (@fin_in A); crush. case E: _ / (@fin_inP A) => //= *.
Qed.
