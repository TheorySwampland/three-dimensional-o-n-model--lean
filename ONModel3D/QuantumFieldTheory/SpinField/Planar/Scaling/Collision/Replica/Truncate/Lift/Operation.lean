module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Definition

/-! The vertical sum commutes with a fixed external insertion, reversing
both sheets, and a finite linear combination of external words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open Collision.Group (mix SummableAt mix_add mix_swap mix_finsetSum)

variable {I : Type} [Fintype I] {v : I → ℝ} {F G : Table I}

theorem Converges.shift (hF : Converges v F) (p n s t : I → ℕ) :
    Converges v (fun a b c d => F (a + p) (b + n) (c + s) (d + t)) := by
  intro a b c d
  simpa only [add_right_comm _ p, add_right_comm _ n, add_right_comm _ s, add_right_comm _ t]
    using hF (a + p) (b + n) (c + s) (d + t)

theorem lift_shift (v : I → ℝ) (F : Table I) (p n s t : I → ℕ) :
    lift v (fun a b c d => F (a + p) (b + n) (c + s) (d + t)) =
      fun a b c d => lift v F (a + p) (b + n) (c + s) (d + t) := by
  funext a b c d
  simp only [lift, add_right_comm _ p, add_right_comm _ n, add_right_comm _ s, add_right_comm _ t]

theorem Converges.swap (hF : Converges v F) :
    Converges v (fun p n s t => F n p t s) :=
  fun p n s t => (hF n p t s).swap

theorem lift_swap (v : I → ℝ) (F : Table I) :
    lift v (fun p n s t => F n p t s) = fun p n s t => lift v F n p t s := by
  funext p n s t
  exact mix_swap v (fun a b => F (n + a) (p + b) (t + a) (s + b))

theorem Converges.add (hF : Converges v F) (hG : Converges v G) :
    Converges v (fun p n s t => F p n s t + G p n s t) :=
  fun p n s t => (hF p n s t).add (hG p n s t)

theorem Converges.lift_add (hF : Converges v F) (hG : Converges v G) :
    lift v (fun p n s t => F p n s t + G p n s t) =
      fun p n s t => lift v F p n s t + lift v G p n s t := by
  funext p n s t
  exact mix_add (hF p n s t) (hG p n s t)

theorem Converges.const_mul (hF : Converges v F) (c : ℝ) :
    Converges v (fun p n s t => c * F p n s t) :=
  fun p n s t => (hF p n s t).const_mul c

theorem Converges.lift_const_mul (hF : Converges v F) (c : ℝ) :
    lift v (fun p n s t => c * F p n s t) = fun p n s t => c * lift v F p n s t := by
  funext p n s t
  exact (((hF p n s t).hasSum.mul_left c).congr_fun fun _ => mul_left_comm _ _ _).tsum_eq

theorem Converges.finsetSum {J : Type} (u : Finset J) (H : J → Table I)
    (h : ∀ i ∈ u, Converges v (H i)) :
    Converges v (fun p n s t => ∑ i ∈ u, H i p n s t) :=
  fun p n s t => SummableAt.finsetSum u
    (fun i a b => H i (p + a) (n + b) (s + a) (t + b)) (fun i hi => h i hi p n s t)

theorem lift_finsetSum {J : Type} (u : Finset J) (H : J → Table I)
    (h : ∀ i ∈ u, Converges v (H i)) :
    lift v (fun p n s t => ∑ i ∈ u, H i p n s t) =
      fun p n s t => ∑ i ∈ u, lift v (H i) p n s t := by
  funext p n s t
  exact mix_finsetSum u (fun i a b => H i (p + a) (n + b) (s + a) (t + b))
    (fun i hi => h i hi p n s t)

variable (w : I → ℝ) {H : I → I → Table I}

theorem Converges.pairs (h : ∀ i j, Converges v (H i j)) : Converges v (pairs w H) :=
  Converges.finsetSum Finset.univ
    (fun i p n s t => ∑ j, w i * w j * H i j p n s t)
    fun i _ => Converges.finsetSum Finset.univ
      (fun j p n s t => w i * w j * H i j p n s t) fun j _ =>
        (h i j).const_mul (w i * w j)

theorem lift_pairs (h : ∀ i j, Converges v (H i j)) :
    lift v (pairs w H) = pairs w (fun i j => lift v (H i j)) := by
  let A (i j : I) : Table I := fun p n s t => w i * w j * H i j p n s t
  have hs (i j : I) : Converges v (A i j) := (h i j).const_mul _
  let B (i : I) : Table I := fun p n s t => ∑ j, A i j p n s t
  have ht (i : I) : Converges v (B i) :=
    Converges.finsetSum Finset.univ (A i) (fun j _ => hs i j)
  change lift v (fun p n s t => ∑ i, B i p n s t) = _
  rw [lift_finsetSum Finset.univ B (fun i _ => ht i)]
  funext p n s t
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold B
  rw [lift_finsetSum Finset.univ (A i) (fun j _ => hs i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold A
  rw [(h i j).lift_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
