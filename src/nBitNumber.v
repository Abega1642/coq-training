From Coq Require Import Arith Lia.

Definition G (n : nat) : Type := { k : nat | k < 2 ^ n }.

Lemma two_pow_nonzero : forall ( n : nat ), 2 ^ n <> 0.
Proof.
  intros n.
  apply Nat.pow_nonzero.
  discriminate.
Qed.

Lemma two_pow_positive : forall ( n : nat ), 0 < 2 ^ n.
Proof.
  intros n.
  apply Nat.neq_0_lt_0.
  apply two_pow_nonzero.
Qed.

Lemma mod_two_pow_bounded : forall ( n x : nat ), x mod 2 ^ n < 2 ^ n.
Proof.
  intros n x.
  apply Nat.mod_upper_bound.
  apply two_pow_nonzero.
Qed.

(** wrap n x is the reduction x mod 2^n, seen as an element of G n **)
Definition wrap ( n x : nat ) : G n :=
  exist _ ( x mod 2 ^ n ) ( mod_two_pow_bounded n x ).

Definition G_zero ( n : nat ) : G n :=
  exist _ 0 ( two_pow_positive n ).

Definition G_add ( n : nat ) ( a b : G n ) : G n :=
  wrap n ( proj1_sig a + proj1_sig b ).

Definition G_opp ( n : nat ) ( a : G n ) : G n :=
  wrap n ( 2 ^ n - proj1_sig a ).

Definition cast ( k n : nat ) ( a : G k ) : G n :=
  wrap n ( proj1_sig a ).

Lemma G_eq_of_val_eq :
  forall ( n : nat ) ( a b : G n ), proj1_sig a = proj1_sig b -> a = b.
Proof.
  intros n [ a H_a ] [ b H_b ] H.
  simpl in H.
  subst b.
  f_equal.
  apply le_unique.
Qed.

Theorem G_add_zero_l :
  forall ( n : nat ) ( a : G n ), G_add n ( G_zero n ) a = a.
Proof.
  intros n [ a H_a ].
  apply G_eq_of_val_eq.
  simpl.
  apply Nat.mod_small.
  exact H_a.
Qed.

Theorem G_add_zero_r :
  forall ( n : nat ) ( a : G n ), G_add n a ( G_zero n ) = a.
Proof.
  intros n [ a H_a ].
  apply G_eq_of_val_eq.
  simpl.
  rewrite Nat.add_0_r.
  apply Nat.mod_small.
  exact H_a.
Qed.

Theorem G_add_associative :
  forall ( n : nat ) ( a b c : G n ),
    G_add n ( G_add n a b ) c = G_add n a ( G_add n b c ).
Proof.
  intros n [ a H_a ] [ b H_b ] [ c H_c ].
  apply G_eq_of_val_eq.
  simpl.
  rewrite Nat.Div0.add_mod_idemp_l.
  rewrite Nat.Div0.add_mod_idemp_r.
  rewrite Nat.add_assoc.
  reflexivity.
Qed.

Theorem G_add_commutative :
  forall ( n : nat ) ( a b : G n ), G_add n a b = G_add n b a.
Proof.
  intros n [ a H_a ] [ b H_b ].
  apply G_eq_of_val_eq.
  simpl.
  rewrite Nat.add_comm.
  reflexivity.
Qed.

Theorem G_opp_add_l :
  forall ( n : nat ) ( a : G n ), G_add n ( G_opp n a ) a = G_zero n.
Proof.
  intros n [ a H_a ].
  apply G_eq_of_val_eq.
  simpl.
  rewrite Nat.Div0.add_mod_idemp_l.
  rewrite Nat.sub_add.
  - apply Nat.Div0.mod_same.
  - apply Nat.lt_le_incl.
    exact H_a.
Qed.

Theorem G_opp_add_r :
  forall ( n : nat ) ( a : G n ), G_add n a ( G_opp n a ) = G_zero n.
Proof.
  intros n a.
  rewrite G_add_commutative.
  apply G_opp_add_l.
Qed.

Lemma mod_two_pow_absorbs_larger_modulus :
  forall ( n k x : nat ), n <= k -> ( x mod 2 ^ k ) mod 2 ^ n = x mod 2 ^ n.
Proof.
  intros n k x H.
  replace ( 2 ^ k ) with ( 2 ^ n * 2 ^ ( k - n ) ).
  - rewrite Nat.Div0.mod_mul_r.
    rewrite ( Nat.mul_comm ( 2 ^ n ) ).
    rewrite Nat.Div0.mod_add.
    apply Nat.Div0.mod_mod.
  - rewrite <- Nat.pow_add_r.
    f_equal.
    lia.
Qed.

Theorem cast_preserves_operation :
  forall ( n k : nat ) ( a b : G k ),
    n <= k ->
    cast k n ( G_add k a b ) = G_add n ( cast k n a ) ( cast k n b ).
Proof.
  intros n k [ a H_a ] [ b H_b ] H.
  apply G_eq_of_val_eq.
  simpl.
  rewrite mod_two_pow_absorbs_larger_modulus by exact H.
  apply Nat.Div0.add_mod.
Qed.

Theorem cast_preserves_identity :
  forall ( n k : nat ), cast k n ( G_zero k ) = G_zero n.
Proof.
  intros n k.
  apply G_eq_of_val_eq.
  simpl.
  apply Nat.Div0.mod_0_l.
Qed.