module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale

/-! At each temperature in the closed interval, the magnetic two-point
function and the second harmonic share a strict exponent margin. The
same free state is used for both charges and for the fourth moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open Filter MeasureTheory QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial axial_nonneg boxSum_pos)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Charge (gap mass)
open Shift.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record

variable (b : Temperature) {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Include the finite initial radii in the strict deficit. -/
theorem deficit (hν : IsFreeBoundaryState b.value ν) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ R : ℕ, ζ ≤ gap ν R := by
  have : NonGaussian.IsBoundaryPhase b.value := ⟨b.state⟩
  obtain ⟨ζ,hζ,he⟩ := (contact_bounds b hν).deficit
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  obtain ⟨i,_,hi⟩ := (Finset.range (K+1)).exists_min_image (gap ν)
    ⟨K,Finset.mem_range.mpr (Nat.lt_succ_self K)⟩
  refine ⟨min ζ (gap ν i),lt_min hζ (Planar.Scaling.Record.Axis.gap_pos hν i),fun R => ?_⟩
  rcases le_total K R with h|h
  · exact (min_le_left ..).trans (hK R h)
  · exact (min_le_right ..).trans (hi R (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

/-- One common choice of constants for all integer radii in the row.
The last two bounds are for the true second-harmonic mass and the
square root of its axial two-point function. -/
theorem power (hν : IsFreeBoundaryState b.value ν) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
      ∀ s R : ℕ, 1 ≤ s → s ≤ R →
        c * ((R : ℝ)/s)^(3/2+ε) ≤ boxSum ν R / boxSum ν s ∧
        boxSum ν R / boxSum ν s ≤ C * ((R : ℝ)/s)^(2-ε) ∧
        c * ((R : ℝ)/s)^(1+ε) * axial ν R ≤ axial ν s ∧
        axial ν s ≤ C * ((R : ℝ)/s)^(3/2-ε) * axial ν R ∧
        mass ν s ≤ C * ((s : ℝ)/R)^(2*ε) * mass ν R ∧
        amplitude ν s ≤ C * ((R : ℝ)/s)^(3/2-ε) * amplitude ν R := by
  have : NonGaussian.IsBoundaryPhase b.value := ⟨b.state⟩
  obtain ⟨η,c,D,hη,hη',hc,hD,hg⟩ := (contact_bounds b hν).growth
  obtain ⟨δ,A,hδ,hA,hq⟩ := (contact_bounds b hν).charge
  obtain ⟨H,hH,hh⟩ := Axis.harmonic_history b hν hδ hA
  let ε := min η (δ/2)
  let C := max D (max A H)
  have hε : 0 < ε := lt_min hη (half_pos hδ)
  have h₁ : ε ≤ η := min_le_left ..
  have h₂ : 2*ε ≤ δ := by linarith only [show ε ≤ δ/2 from min_le_right ..]
  have hd : D ≤ C := le_max_left ..
  have ha : A ≤ C := (le_max_left _ _).trans (le_max_right ..)
  have hb : H ≤ C := (le_max_right _ _).trans (le_max_right ..)
  refine ⟨ε,c,C,hε,h₁.trans hη',hc,hD.trans_le hd,fun s R hs hsr => ?_⟩
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hs.trans hsr)
  have ht := (one_le_div hs').mpr (Nat.cast_le.mpr hsr : (s : ℝ) ≤ R)
  have ht' := (div_le_one hR).mpr (Nat.cast_le.mpr hsr : (s : ℝ) ≤ R)
  have hgR := axial_nonneg hν R
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hg s R hs hsr
  have h₇ {x y : ℝ} (hxy : x ≤ y) := Real.rpow_le_rpow_of_exponent_le ht hxy
  refine ⟨(mul_le_mul_of_nonneg_left (h₇ (add_le_add_right h₁ _)) hc.le).trans h₃,
    h₄.trans (mul_le_mul hd (h₇ (sub_le_sub_left h₁ _)) (by positivity) (hD.trans_le hd).le),
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h₇ (add_le_add_right h₁ _)) hc.le) hgR).trans h₅,
    h₆.trans (mul_le_mul_of_nonneg_right (mul_le_mul hd (h₇ (sub_le_sub_left h₁ _))
      (by positivity) (hD.trans_le hd).le) hgR),?_,?_⟩
  · exact (hq R s hs hsr).trans (mul_le_mul_of_nonneg_right (mul_le_mul ha
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) ht' h₂)
      (by positivity) (hD.trans_le hd).le) (NonGaussian.Charge.mass_pos hν R).le)
  · have h := hh R (hq R) s hs hsr
    rw [show (s : ℝ)/R = ((R : ℝ)/s)⁻¹ by rw [inv_div],
      ← Real.rpow_neg_one,← Real.rpow_mul (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hb
      (h₇ (by linarith only [h₂])) (by positivity) (hD.trans_le hd).le)
      (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
