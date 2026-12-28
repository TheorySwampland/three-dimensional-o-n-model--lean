module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Bend
import Mathlib.Tactic.Module

/-! Exterior word estimates for a pair whose center runs in the two
opposite directions. The inverse radius factor is fixed and cancels
when the diameter is rescaled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {n : ℕ} {y : Config 2 n} {p q : Point 2}

theorem shift_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (hne : p ≠ q) :
    PowerBound (fun t => doublet K Δ l y p q t - doublet K Δ l y (-q) (-p) t) (2*Δ+1) ∧
    PowerBound (fun t => doublet K Δ l y p q t + doublet K Δ l y (-q) (-p) t -
      2 * doublet K Δ l y (half p q) (-(half p q)) t) (2*Δ+2) := by
  let a := (1 / 2 : ℝ) • (p + q)
  let r := radius (half p q)
  have hr : 0 < r := radius_pos (half_ne hne)
  let u : Direction := ⟨r⁻¹ • half p q, by
    rw [radius_smul (inv_pos.mpr hr).le]
    exact inv_mul_cancel₀ hr.ne'⟩
  have hu : r • u.val = half p q := smul_inv_smul₀ hr.ne' _
  have hp : p - a = r • u.val := by rw [hu]; unfold a half; module
  have hq : q - a = -(r • u.val) := by rw [hu]; unfold a half; module
  have hp' : -q - -a = r • u.val := by
    rw [show -q - -a = -(q - a) by abel, hq, neg_neg]
  have hq' : -p - -a = -(r • u.val) := by rw [← hp]; abel
  have hc := magneticExtension_conformal hν hS h
  have hF := outside_smooth hc l hy ho a
  have hU := centered_scale hν hS h u hr
  have ht : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) :=
    (UniqueCFT.tendsto_pos_mul_zero hr).congr fun _ => mul_comm _ _
  have he := translate_exterior ho a
  have he' : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    by simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  constructor
  · apply ((hU.inner (odd_difference hF)).const_mul ((r ^ (2 * Δ))⁻¹)).congr
    filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ)),
      eventually_nhdsWithin_of_eventually_nhds he,
      eventually_nhdsWithin_of_eventually_nhds (he'.eventually he)] with t ht' h₁ h₂ h₃
    have hw : translate y (-a) t = translate y a (-t) := by funext i; simp [translate]
    have hv := doublet_shift hc l hy (a := -a) (by rw [hw]; exact h₃) ht' hr h₁.2 hp' hq'
    rw [hw] at hv
    rw [doublet_shift hc l hy h₂ ht' hr h₁.2 hp hq, hv, centered, inner_sub_left,
      real_inner_smul_left, inner_sub_right, inner_sub_right,
      vacuum_translate hc l hy ho a h₂, vacuum_translate hc l hy ho a h₃]
    ring
  · apply ((hU.inner (second_difference hF)).const_mul ((r ^ (2 * Δ))⁻¹)).congr
    filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ)),
      eventually_nhdsWithin_of_eventually_nhds he,
      eventually_nhdsWithin_of_eventually_nhds (he'.eventually he)] with t ht' h₁ h₂ h₃
    rw [← hu, symmetric_difference hc l hy ho ht' hr h₁.2 hp hq h₂ h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
