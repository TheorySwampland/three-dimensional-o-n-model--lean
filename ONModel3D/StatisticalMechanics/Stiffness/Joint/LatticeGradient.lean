module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeShift
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Transport

/-! The flux of a sampled smooth angle is the current field of a difference quotient
at bond midpoints. The difference quotient converges to the gradient, so the flux and
the current field of the gradient differ by a null family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation LineDeriv
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative testMul tendsto_shift_quotient)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The rotation angles `R^(-1/2) g(x/R)`. -/
def angle (r : Scale) (g : RealTest) (hg : HasCompactSupport (⇑g)) : Site →₀ ℝ :=
  r.val ^ (-(1:ℝ)/2) • compactSample r g hg

theorem angle_apply (r : Scale) (g : RealTest) (hg : HasCompactSupport (⇑g)) (x : Site) :
    angle r g hg x = r.val ^ (-(1:ℝ)/2) * g (samplePoint r x) := rfl

/-- The symmetric difference quotient over one bond. -/
def slope (r : Scale) (g : RealTest) (i : Fin 3) : RealTest :=
  r.val • (shiftProbe (-half r i) g - shiftProbe (half r i) g)

theorem samplePoint_end (r : Scale) (i : Fin 3) (x : Site) :
    bondPoint r i x + half r i = samplePoint r (x + Pi.single i 1) := by
  have hp : r.val ≠ 0 := r.property.ne'
  rw [bondPoint, half, add_assoc, ← add_smul, samplePoint_add]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [samplePoint, Pi.single_eq_same, Int.cast_one, Pi.smul_apply, smul_eq_mul, mul_one]
    field_simp
    norm_num
  · simp [samplePoint, Pi.single_eq_of_ne hj]

theorem slope_bond (r : Scale) (g : RealTest) (i : Fin 3) (x : Site) :
    slope r g i (bondPoint r i x) =
      r.val * (g (samplePoint r (x + Pi.single i 1)) - g (samplePoint r x)) := by
  have h : bondPoint r i x - half r i = samplePoint r x := by
    rw [bondPoint, half, add_sub_cancel_right]
  rw [slope, smul_apply, sub_apply, shiftProbe_apply, shiftProbe_apply, sub_neg_eq_add,
    samplePoint_end, h, smul_eq_mul]

theorem rpow_three_half (r : Scale) :
    r.val ^ (-(3:ℝ)/2) * r.val = r.val ^ (-(1:ℝ)/2) := by
  have hr : (0:ℝ) < r.val := r.property
  nth_rewrite 2 [← Real.rpow_one r.val]
  rw [← Real.rpow_add hr]
  norm_num

/-- The flux of the angles is minus the current field of the difference quotient. -/
theorem flux_angle (r : Scale) (g : RealTest) (hg : HasCompactSupport (⇑g))
    (σ : SpinConfiguration N) :
    Ward.flux β T (angle r g hg) σ = -currentField β T r (slope r g) σ := by
  rw [currentField_eq_sum (P := incidentBonds (angle r g hg).support), Ward.flux,
    ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [slope_bond, angle_apply, angle_apply, ← rpow_three_half r]
    ring
  · intro x i h
    rw [mem_incident]
    by_contra hn
    rw [not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff, angle_apply,
      angle_apply] at hn
    have hp := (Real.rpow_pos_of_pos r.property (-(1:ℝ)/2)).ne'
    have h1 : g (samplePoint r x) = 0 := (mul_eq_zero.mp hn.1).resolve_left hp
    have h2 : g (samplePoint r (x + Pi.single i 1)) = 0 := (mul_eq_zero.mp hn.2).resolve_left hp
    exact h (by rw [slope_bond, h1, h2, sub_self, mul_zero])

theorem compact_slope (r : Scale) {g : RealTest} (hg : HasCompactSupport (⇑g)) (i : Fin 3) :
    HasCompactSupport (⇑(slope r g i)) := by
  have hc (z : Point 2) : HasCompactSupport (⇑(shiftProbe z g)) :=
    hg.comp_homeomorph (Homeomorph.subRight z)
  exact ((hc _).sub (hc _)).smul_left (f := fun _ => r.val)

/-- The difference quotient converges to the derivative in the Schwartz topology. -/
theorem tendsto_slope (g : RealTest) (i : Fin 3) :
    Tendsto (fun r => slope r g i) atTop (𝓝 (axisDerivative i g)) := by
  let e : Point 2 := Pi.single i 1
  let q (h : ℝ) : RealTest := h⁻¹ • (g.compSubConstCLM ℝ ((0+h) • e) - g.compSubConstCLM ℝ ((0:ℝ) • e))
  have h0 : g.compSubConstCLM ℝ ((0:ℝ) • e) = g := by
    ext z
    simp
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (-axisDerivative i g)) := by
    have h := tendsto_shift_quotient e g 0
    rw [h0, lineDerivOp_left_neg] at h
    refine h.congr fun s => ?_
    simp only [q, h0]
  have hr : Tendsto (fun r : Scale => (2 * r.val)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r => ?_⟩
    · have h := tendsto_inv_scale.const_mul (2:ℝ)⁻¹
      rw [mul_zero] at h
      exact h.congr fun r => (mul_inv _ _).symm
    · exact inv_ne_zero (mul_ne_zero two_ne_zero r.property.ne')
  have hr' : Tendsto (fun r : Scale => -(2 * r.val)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r => ?_⟩
    · have h := (tendsto_nhdsWithin_iff.mp hr).1.neg
      rwa [neg_zero] at h
    · exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero r.property.ne'))
  have h := ((hq.comp hr).add (hq.comp hr')).const_smul (-(2:ℝ)⁻¹)
  have hl : -(2:ℝ)⁻¹ • (-axisDerivative i g + -axisDerivative i g) = axisDerivative i g := by
    module
  rw [hl] at h
  refine h.congr fun r => ?_
  have h1 : q (2 * r.val)⁻¹ = (2 * r.val) • (shiftProbe (half r i) g - g) := by
    simp only [q, h0, zero_add, inv_inv]
    rfl
  have h2 : q (-(2 * r.val)⁻¹) = -(2 * r.val) • (shiftProbe (-half r i) g - g) := by
    simp only [q, h0, zero_add, inv_neg, inv_inv, neg_smul (2 * r.val)⁻¹]
    rfl
  change -(2:ℝ)⁻¹ • (q (2 * r.val)⁻¹ + q (-(2 * r.val)⁻¹)) = _
  rw [h1, h2, slope]
  module

theorem tendsto_slope_norm (g : RealTest) (i : Fin 3) :
    Tendsto (fun r => sampleNorm (slope r g i - axisDerivative i g)) atTop (𝓝 0) := by
  have h := (continuous_sampleNorm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr (tendsto_slope g i))
  rw [map_zero] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
