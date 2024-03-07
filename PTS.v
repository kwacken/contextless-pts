Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Require Import Utf8.

From ZTactics Require Import Generic.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.

HB.mixin Record isPTS S of Equality S :=
  { Ax : S → S → Prop
  ; Rl : S → S → Prop
  }.

HB.structure Definition PTS := { S of isPTS S & }.

(******************** Binders ********************)

Inductive binder : Set := binder_lambda | binder_pi.

Definition binder_eq (x y : binder): bool :=
  match x, y with
  | binder_lambda, binder_lambda => true
  | binder_pi, binder_pi => true
  | _, _ => false
  end.

Lemma binder_eqP : Equality.axiom binder_eq.
  case; case; obvious.
Qed.

HB.instance Definition _ := hasDecEq.Build binder binder_eqP.

