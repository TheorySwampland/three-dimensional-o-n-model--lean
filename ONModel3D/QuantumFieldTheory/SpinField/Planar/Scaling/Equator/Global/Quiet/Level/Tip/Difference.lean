module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Latitude
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound on the longest extension on one mesh controls the difference
from the pole on every coarser mesh, including its integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open MeasureTheory Real Set
open Loop (Weight patch)
open Loop.Ratio (radius)
open Physical (poleValue increment)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {η : ℝ × ℝ → ℝ} {ε : ℝ} {i j : ℕ}

/-- An integrable bound for the charge per unit angle. -/
def Priced (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (η : ℝ × ℝ → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ b : ℝ × ℝ → ℝ, 0 ≤ b ∧ Integrable (fun z => η z * b z) ∧ (∫ z, η z * b z) ≤ ε ∧
    ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      terminalCharge ξ (placed M (orbit z)) (radius z) (Loop.arc n) ≤ ENNReal.ofReal (Loop.arc n * b z)

private def gap (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (η : ℝ × ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  η z * (poleValue ξ (placed M (orbit z)) (radius z) -
    Quiet.field (poleValue ξ (placed M (orbit z))) (increment ξ (placed M (orbit z))) n (radius z))

private theorem measurable_gap [TopologicalSpace.SeparableSpace H] (v : Vacuum ξ) (hM : Seamless M)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (n : ℕ) : Measurable (gap ξ M η n) := by
  have hp : MeasurableSet patch := measurableSet_Ioo.prod measurableSet_Ioo
  apply measurable_of_restrict_of_restrict_compl hp
  · change Measurable fun z : patch => gap ξ M η n z
    simp only [gap,Quiet.field,reading,sub_sub_cancel,prefixCost,increment_eq]
    exact (hw.smooth.continuous.measurable.comp measurable_subtypeVal).mul
      ((measurable_const (a := (2:ℝ))).mul (Finset.measurable_fun_sum
        (Finset.Ioc (4*n) (12*n)) fun l _ => Finset.measurable_fun_sum (Finset.Ioc 0 (l-2))
          fun k _ => (Read.measurable_slot v.unit hM n k).ennreal_toReal))
  have hz : (patchᶜ).domRestrict (gap ξ M η n) = fun _ => 0 := by
    funext z
    have he : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => z.property (hη h)
    rw [Set.domRestrict_apply,gap,he,zero_mul]
  rw [hz]
  exact measurable_const

private theorem gap_le (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M)
    (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) (hji : j ≤ i)
    {z : ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b) (hc : z ∈ patch →
      terminalCharge ξ (placed M (orbit z)) (radius z) (Loop.arc (2^i)) ≤
        ENNReal.ofReal (Loop.arc (2^i) * b)) :
    gap ξ M η (2^j) z ≤ 2 * π * (η z * b) := by
  by_cases hz : z ∈ patch
  · have hi : 0 < (2:ℕ)^i := pow_pos two_pos _
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc hz)
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc hz)
    rw [ENNReal.toReal_ofReal (mul_nonneg (Loop.Lattice.angle_pos hi).le hb)] at hu
    have hm := hM.placed (orbit_pos hz)
    have ht := hr.placed (orbit_pos hz)
    have hk := ratio_mem hz
    have hp := terminal_finite v hm ht hk hi hf
    rw [gap]
    refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_sub_left
      (field_antitone v hm ht hk hji hp) _).trans
        ((terminal_bound v hm ht hk hi hf).trans
          (mul_le_mul_of_nonneg_left hu (by positivity)))) (hn z)) ?_
    rw [← mul_assoc (16 * _ : ℝ),mul_assoc (16:ℝ),Loop.Lattice.width hi,UniqueCFT.Geometry.angleWidth]
    exact le_of_eq (by ring)
  have he : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hη h)
  simp only [gap,he,zero_mul,mul_zero,le_refl]

theorem Priced.distance [TopologicalSpace.SeparableSpace H] (h : Priced ξ M η (2^i) ε)
    (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hp : Integrable fun z => η z * poleValue ξ (placed M (orbit z)) (radius z))
    (hji : j ≤ i) :
    (∫ z, η z * poleValue ξ (placed M (orbit z)) (radius z)) - sourceTable ξ M η (2^j) ∈
      Icc 0 (2 * π * ε) := by
  obtain ⟨b,hb,hb',hc,hd⟩ := h
  have hg (z : ℝ × ℝ) : 0 ≤ gap ξ M η (2^j) z :=
    mul_nonneg (hn z) (sub_nonneg.mpr (field_le ..))
  have hu := hb'.const_mul (2*π)
  have he : ∀ᵐ z : ℝ × ℝ, gap ξ M η (2^j) z ≤ 2 * π * (η z * b z) :=
    hd.mono fun z hz => gap_le v hM hr hη hn hji (hb z) hz
  have hi : Integrable (gap ξ M η (2^j)) :=
    hu.mono' (measurable_gap v hM hw hη _).aestronglyMeasurable <|
      he.mono fun z hz => by rw [Real.norm_of_nonneg (hg z)]; exact hz
  have hx : sourceTable ξ M η (2^j) =
      ∫ z, η z * poleValue ξ (placed M (orbit z)) (radius z) - gap ξ M η (2^j) z := by
    simp only [sourceTable,gap,mul_sub,sub_sub_cancel]
  rw [hx,integral_sub hp hi,sub_sub_cancel]
  refine ⟨integral_nonneg hg,(integral_mono_ae hi hu he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
