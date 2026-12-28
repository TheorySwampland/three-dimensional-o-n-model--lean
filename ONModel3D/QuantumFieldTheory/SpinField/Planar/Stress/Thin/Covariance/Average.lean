module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.CubicBump

/-! # Averaging an off-axis displacement against two probability windows

Each factor contributes its cell volume. Their product leaves one
factor q multiplying the lattice covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt)

def atom (q : ℕ) (f : RealTest) (i : Site) : ℝ :=
  (q : ℝ)⁻¹ ^ 3 * f (Law.point q i)

def mass (q : ℕ) (f : RealTest) : ℝ :=
  ∑ x ∈ box (q^2), atom q f x

theorem mass_limit {x : Point 2} {r : ℝ} {f : RealTest} (hf : IsUnitBumpAt f x r) :
    Tendsto (fun q : ℕ => mass q f) atTop (𝓝 1) := by
  have ht := Critical.tendsto_gridMass
    (Spectral.vanishing_spacing (meshScale_grows tendsto_id)) f
  rw [hf.mass] at ht
  refine ht.congr' ?_
  filter_upwards [outside_cutoff f hf.hasCompactSupport,eventually_ge_atTop 1] with q h hq
  let b := Spectral.spacing (meshScale q)
  have he (i) : b.val ^ 3 * f (latticePoint b.val i) = atom q f i := by
    have hv : b.val = (q : ℝ)⁻¹ := congrArg Inv.inv (meshScale_val hq)
    have hx : latticePoint b.val i = Law.point q i := by
      funext j
      change b.val * (i j : ℝ) = (i j : ℝ) / q
      rw [hv, div_eq_inv_mul]
    rw [atom, hx, hv]
  change gridMass b f = _
  simp only [gridMass, he, mass]
  exact tsum_eq_sum fun i hi => by rw [atom, h i hi, mul_zero]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem read_pair (hν : IsFreeBoundaryState betaChi ν) (s : ℕ)
    {q : ℕ} (hq : 1 ≤ q) (f g : RealTest) :
    (∫ σ, Law.reading ν s q f σ * Law.reading ν s q g σ ∂ν.toMeasure) =
      ∑ i ∈ box (q^2), ∑ j ∈ box (q^2), atom q f i * atom q g j * (q * D ν s (j-i)) := by
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Law.reading, Law.reading, finite_pair hν]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Law.weight, Law.weight, mul_mul_mul_comm, ← sq,
      ← Real.rpow_mul_natCast hp.le,
      show -(5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_natCast, atom, atom]
  field_simp

theorem average {f g : RealTest} {z : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r)
    (hν : IsFreeBoundaryState betaChi ν) (s : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a ε : ℝ}
    (h : ∀ j : Site, ‖Law.point q j - z‖ ≤ 2*r → |(q : ℝ) * D ν s j - a| ≤ ε) :
    |(∫ σ, Law.reading ν s q f σ * Law.reading ν s q g σ ∂ν.toMeasure)
      - mass q f * mass q g * a| ≤ mass q f * mass q g * ε := by
  let V := box (q^2)
  let w (i j : Site) := atom q f i * atom q g j
  have hw (i j) : 0 ≤ w i j := by
    have hi : 0 ≤ f (Law.point q i) := hf.nonneg _
    have hj : 0 ≤ g (Law.point q j) := hg.nonneg _
    unfold w atom
    positivity
  have he : mass q f * mass q g = ∑ i ∈ V, ∑ j ∈ V, w i j :=
    Finset.sum_mul_sum _ _ _ _
  rw [read_pair hν s hq, he]
  simp only [V, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun j _ => ?_
  change |w i j * ((q : ℝ) * D ν s (j-i)) - w i j * a| ≤ w i j * ε
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i j)]
  by_cases hi : f (Law.point q i) = 0
  · simp [w, atom, hi]
  by_cases hj : g (Law.point q j) = 0
  · simp [w, atom, hj]
  refine mul_le_mul_of_nonneg_left (h _ ?_) (hw _ _)
  have h₁ := Metric.mem_closedBall.mp (hf.support hi)
  have h₂ := Metric.mem_closedBall.mp (hg.support hj)
  rw [dist_zero_right] at h₁
  rw [dist_eq_norm] at h₂
  rw [point_sub, sub_right_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans_eq (two_mul _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
