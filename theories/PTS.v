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

Record PTS_Morphism (S1 S2 : PTS.type) :=
  { sort_map : S1 → S2
  ; sort_map_preserves_ax : ∀ s1 s2, Ax s1 s2 → Ax (sort_map s1) (sort_map s2)
  ; sort_map_preserves_rl : ∀ s1 s2, Rl s1 s2 → Rl (sort_map s1) (sort_map s2)
  }.


(******************** Binders ********************)

Inductive binder (s : PTS.type) : Type := binder_lambda : s → s → binder s | binder_pi : s → s → binder s.

Definition binder_eq {s} (x y : binder s): bool :=
  match x, y with
  | binder_lambda s1 s2, binder_lambda s1' s2' => (s1 == s1') && (s2 == s2')
  | binder_pi s1 s2, binder_pi s1' s2' => (s1 == s1') && (s2 == s2')
  | _, _ => false
  end.

Lemma binder_eqP {s} : Equality.axiom (@binder_eq s).
  case=> [] ? ?; case=> [] //= *; do 2 (try case_eqp); constructor; crush.
Qed.

HB.instance Definition _ {s} := hasDecEq.Build (binder s) (@binder_eqP s).

