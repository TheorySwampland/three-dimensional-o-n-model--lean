module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Curvature
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! Bounds on an axial reading at an arbitrary temperature. Everything
in this file requires only reflection positivity, spin symmetry and
nonnegative spin correlations. The constants are independent of the
infinite-volume state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (Regular)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ}

theorem regular_upper (h : Regular ν) (hr : 1 ≤ r) :
    axial ν r ≤ pointDecayConstant * boxDensity ν r := by
  rw [boxDensity, ← mul_div_assoc]
  refine Critical.spinTwoPoint_decay h.reflection h.symmetric h.nonneg hr ?_
  simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero
    (Pi.single 0 (r : ℤ)) 0

theorem regular_shell (h : Regular ν) (hR : 1 ≤ R) (hr : r ≤ R)
    (half : boxSum ν r ≤ boxSum ν R / 2) :
    (1/54) * boxDensity ν R ≤ axial ν r := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    have ht := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hR
    norm_num at ht
    exact ht
  have hs := Finset.sum_sdiff (f := twoPoint ν) (Critical.Cut.box_subset hr)
  change ∑ x ∈ box R \ box r, twoPoint ν x + boxSum ν r = boxSum ν R at hs
  have hu : ∑ x ∈ box R \ box r, twoPoint ν x ≤ 27 * (R : ℝ)^3 * axial ν r := by
    refine (Finset.sum_le_card_nsmul _ _ (axial ν r) fun x hx => ?_).trans ?_
    · obtain ⟨i,hi⟩ : ∃ i, r < (x i).natAbs := by
        by_contra! he
        exact (Finset.mem_sdiff.mp hx).2 (Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr (by specialize he i; omega))
      exact (h.le_axial x i).trans (h.axial_antitone hi.le)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hc)
        (h.axial_nonneg _)
  rw [boxDensity, ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hs,hu,half]

/-- The constants in the propagation from one shell to any fixed
multiple are chosen before the state or its temperature. -/
theorem regular_propagate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Regular ν →
      ∀ {r : ℕ} {A : ℝ}, 1 ≤ r → 0 < A → axial ν r ≤ b * A →
        a * A ≤ axial ν (2*r) → c * A ≤ axial ν (L*r) := by
  refine ⟨a^(L+1)/b^L,by positivity,?_⟩
  intro ν h r A hr hA hu hl
  have hp : ∀ n, 0 < axial ν n := by
    intro n
    have h₁ : 0 < axial ν 1 :=
      (mul_pos ha hA).trans_le (hl.trans (h.axial_antitone (by omega)))
    induction n with
    | zero => exact h₁.trans_le (h.axial_antitone zero_le_one)
    | succ n ih =>
      cases n with
      | zero => exact h₁
      | succ n =>
        exact pos_of_mul_pos_right ((sq_pos_of_pos ih).trans_le (h.axial_logConvex n 1))
          (h.axial_nonneg _)
  have he := StatisticalMechanics.PhaseDiagram.Decay.Growth.convex_extend hp
    h.axial_logConvex r r L
  rw [← two_mul] at he
  have hm : axial ν (2*r + L*r) ≤ axial ν (L*r) := h.axial_antitone (Nat.le_add_left ..)
  have ht := (pow_le_pow_left₀ (mul_pos ha hA).le hl (L+1)).trans
    (he.trans (mul_le_mul (pow_le_pow_left₀ (hp _).le hu L) hm (hp _).le (by positivity)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hA L)
  rw [mul_pow,mul_pow,pow_succ A] at ht
  exact (le_of_eq (by ring : _ = a^(L+1) * (A^L*A))).trans (ht.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
