Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import Utf8.
Require Import Finite.
From mathcomp Require Import seq ssreflect ssrbool eqtype.
From HB Require Import structures.

From ZTactics Require Import Generic.

HB.mixin Record hasUnfinite T := {
    choose_new : fin T → T
  ; unfinite_new : ∀ (S : fin T), choose_new S ∉ S
}.

HB.structure Definition Unfinite := { T of hasUnfinite T }.
HB.structure Definition Generative := { T of hasUnfinite T & hasDecEq T }.

Hint Resolve choose_new unfinite_new : core.
(*
HB.mixin Record hasSupport T A of Unfinite A := {
    support : T → fin A
}.

HB.structure Definition Support (A : Unfinite.type) := { T of hasUnfinite T A }.
*)

Definition Cofinite {A B : Type} (f : A → B) (P : B → Prop) : Prop :=
  ∃ (ℵ₁ : fin B), ∀ (x : A), f x ∉ ℵ₁ → P (f x).

Notation "'ℵ' x : A ↓ f , P" := (Cofinite (A:=A) f (fun x => P)) (at level 200, x name, A at level 200, right associativity).

Definition choose_unfinite (A : Unfinite.type) {B} (f : B → fin A) (b : B) : { u : A | u ∉ f b }.
  eauto.
Qed.

Definition choose_singleton (A : Unfinite.type) (a : A) : choose_new {{ a }} ≠ a.
  move=> ?. apply (unfinite_new {{ a }}). by rw.
Qed.

Definition unfinite_link {eT T : Type} {f : T -> eT} {g : eT -> T} (canfg : forall x, f (g x) = x) := T.

Section TransferUnfinite.

Context {T : Type} {eT : Unfinite.type} {f : T → eT} {g : eT → T}.
Context (canfg : ∀ x, f (g x) = x).

Definition unfinite_link_new     x : unfinite_link canfg     := g (choose_new (fin_map f x)).
Lemma unfinite_link_unfinite_new x : unfinite_link_new x ∉ x.
  move/(fin_in_map f). rw by apply unfinite_new.
Qed.

HB.instance Definition _ := hasUnfinite.Build (unfinite_link canfg) unfinite_link_unfinite_new.

End TransferUnfinite.

Section Annotated.
  Variable V : Generative.type.

  Section Basic.
  Variable A : Type.

  Inductive Annotated : A → Type :=
  | annotated_unfinite : ∀ a, V → Annotated a.

  Hint Constructors Annotated : core.

  Definition Annotated_box := { a : A & Annotated a }.

  Definition annotated_box   {a} (x : Annotated a)  : Annotated_box        := existT _ _ x.
  Definition annotated_unbox     (x : Annotated_box): Annotated (projT1 x) := projT2 x.

  Hint Resolve annotated_box annotated_unbox : core.

  Definition annotated_erase {a} (x : Annotated a): V :=
    match x with | annotated_unfinite _ x => x end.

  Definition annotated_box_erase    (x : Annotated_box): V             := annotated_erase (annotated_unbox x).
  Definition annotated_box_unfinite (a : A) (x : V)    : Annotated_box := existT _ a (annotated_unfinite a x).
  Definition annotated_box_smash    (a : A) (x : Annotated_box): Annotated a :=
    annotated_unfinite a (annotated_box_erase x).
  Definition annotated_box_rebuild  (a : A) (v : Annotated_box): Annotated_box := annotated_box (annotated_box_smash a v).

  Lemma annotated_erase_section     : ∀ a x, annotated_erase     (annotated_unfinite     a x) = x. obvious. Qed.
  Lemma annotated_box_erase_section : ∀ a x, annotated_box_erase (annotated_box_unfinite a x) = x. obvious. Qed.

  HB.instance Definition _ a := Unfinite.copy (Annotated a)   (unfinite_link (annotated_erase_section     a)).

  Definition choose_annotated (a : A): fin Annotated_box → Annotated a :=
    fun b => choose_new (fin_map (annotated_box_smash a) b).

  Lemma unfinite_annotated (a : A) (S : fin Annotated_box): annotated_box (choose_annotated a S) ∉ S.
    move/(fin_in_map (annotated_box_smash a) _ _).
    exact: (unfinite_new (fin_map (annotated_box_smash a) S)).
  Qed.

  Definition choose_annotated_box (a : A): fin Annotated_box → Annotated_box :=
    unfinite_link_new (annotated_box_erase_section a).

  Definition unfinite_annotated_box (a : A): ∀ (S : fin Annotated_box), (choose_annotated_box a S) ∉ S :=
    @unfinite_link_unfinite_new _ _ _ _ (annotated_box_erase_section a).

  Lemma choose_annotated_unfinite (a : A) (S : fin Annotated_box): { v : V | (annotated_box_unfinite a v) ∉ S }.
    bind (choose_annotated_box a S)=> H Z.
    bind (@unfinite_annotated_box a S) noeqn.
    rewrite -Z. destruct H. destruct a0. simplify. eauto.
  Qed.

  End Basic.

  Definition annotated_map {A B} {a} (v : Annotated a) (f : A → B): Annotated (f a) :=
    match v with
    | annotated_unfinite a v => annotated_unfinite (f a) v
    end.

  Definition annotated_box_map {A B} (v : Annotated_box A) (f : A → B): Annotated_box B :=
    annotated_box (annotated_map (annotated_unbox v) f).

  Variable A : eqType.
  Implicit Type (a : A).

  Definition annotated_eq {a} (x y : Annotated a): bool :=
    match x, y with
    | annotated_unfinite _ x, annotated_unfinite _ y => x == y
    end.

  Lemma annotated_eqP {a} : Equality.axiom (@annotated_eq a).
    case=> ? ? [] * /=; by [ right | apply: (iffP eqP)=> [-> | [ -> ]] ].
  Qed.

  HB.instance Definition _ {a} := hasDecEq.Build (Annotated a) (@annotated_eqP a).

  Definition annotated_box_eq: ∀ (x y : Annotated_box A), bool.
    move=> [x p1] [y p2].
    case: (@eqP A x y)=> *. subst.
    - exact: (annotated_eq p1 p2).
    - exact: false.
  Defined.


  Lemma annotated_box_eqP : Equality.axiom annotated_box_eq.
    move=> [x p1] [y p2] * /=.
    case: (@eqP A x y)=> *. subst.
    case: (@eqP _ p1 p2) => *; subst; rewrite /eq_rect_r /=.
    apply: (iffP eqP); obvious.
    apply: (iffP eqP); obvious.
    right. by move=> [].
  Qed.

  HB.instance Definition _ := hasDecEq.Build (Annotated_box A) annotated_box_eqP.
End Annotated.

