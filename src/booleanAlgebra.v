Require Import Bool.

Theorem thrid_excluded_principle:
    forall p : bool, p || negb p = true.
Proof.
    intros p.
    destruct p.
    - simpl.
      reflexivity.
    - simpl.
      reflexivity.
Qed.

Theorem commutativity_of_or:
    forall p q : bool, p || q = q || p.
Proof.
    intros p q.
    destruct p.
    - simpl.
      rewrite orb_true_r.
      reflexivity.
    - simpl.
      rewrite orb_false_r.
      reflexivity.
Qed. 

Theorem commutativity_of_and:
    forall p q : bool, p && q = q && p.
Proof.
    intros p q.
    destruct p.
    - simpl.
      rewrite andb_true_r.
      reflexivity.
    - simpl.
      rewrite andb_false_r.
      reflexivity.
Qed.

(* De Morgan *)
Theorem de_morgan:
    forall p q : bool, 
        negb ( p || q ) = ( negb p ) && ( negb q ).
Proof.
    intros p q.
    destruct p eqn:E.
    - simpl.
      reflexivity.
    - simpl.
      reflexivity.
Qed.