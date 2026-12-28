module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Square

/-! # Squared magnetic densities on a single contact ball -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

private theorem spectator_eq (hp : 0 < p) (y : Config 2 n) (i : Fin n) :
    spectator p y i = twoVertex p 0 (y i) y i := by
  simp [spectator, twoVertex, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]

theorem tail_sq (hp : 0 < p) (y : Config 2 n) :
    tailWeight p y ^ 2 ≤ ((n+3:ℕ):ℝ)^n * tailWeight (2*p) y := by
  unfold tailWeight
  rw [← Finset.prod_pow, ← Fin.prod_const n, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  rw [spectator_eq hp, spectator_eq (mul_pos two_pos hp)]
  exact TwoPointRow.vertex_sq_le p 0 (y i) y i

private theorem double_kernel (p : ℝ) (v : Point 2) :
    (1 + ‖v + v‖ ^ (-p))^2 ≤ 2 * (1 + ‖v + v‖ ^ (-(2*p))) := by
  have he : (‖v + v‖ ^ (-p))^2 = ‖v + v‖ ^ (-(2*p)) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _) _ 2, Nat.cast_two, neg_mul, mul_comm p]
  rw [← he]
  linarith only [sq_nonneg (1 - ‖v + v‖ ^ (-p))]

theorem density_sq (hp : 0 < p) (v : Point 2) (Y : Config 2 (n+1)) :
    density p v Y ^ 2 ≤ 4 * ((n+3:ℕ):ℝ)^n * density (2*p) v Y := by
  have hP := TwoPointRow.product_sq_le p v Y
  have hT := mul_le_mul (double_kernel p v) (tail_sq hp (Fin.tail Y))
    (sq_nonneg _) (by positivity)
  have hn := mul_nonneg (by positivity : 0 ≤ ((n+3:ℕ):ℝ)^n)
    (TwoPointRow.product_nonneg (2*p) v Y)
  unfold density
  have ht := sq_nonneg (TwoPointRow.product p v Y -
    (1 + ‖v+v‖ ^ (-p)) * tailWeight p (Fin.tail Y))
  linarith only [hP, hT, hn, ht]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
