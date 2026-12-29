module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the horizontal ray while keeping the perpendicular distance
to the other edge fixed. The translated sharp corner is nested as a
function of the opening, and its total mass varies continuously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M K b a c p : ℝ}

def projected (S : Finset Sweep.Site → ℝ) (b a p : ℝ) :=
  Lo S a (p * (sin b / sin a))

private def sector (b a p : ℝ) : Set ℂ :=
  {z | z.im < 0 ∧ cos a * z.im < sin a * z.re + p * sin b}

private theorem sector_iff (ha : a ∈ Ioo 0 (π/2)) (b p : ℝ) (w : ℂ) :
    w + ((p * (sin b / sin a) : ℝ) : ℂ) ∈ sharp a ↔ w ∈ sector b a p := by
  have he : sin a * (p * (sin b / sin a)) = p * sin b := by
    rw [mul_left_comm,mul_div_cancel₀ _ (acute_sine ha).ne']
  simp only [sharp,sector,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
    Complex.add_re,Complex.ofReal_re,mul_add,he,gt_iff_lt]

private theorem sector_measurable (ha : a ∈ Ioo 0 (π/2)) (b p : ℝ) :
    MeasurableSet (sector b a p) := by
  rw [show sector b a p = (fun z : ℂ => z + ((p * (sin b / sin a) : ℝ) : ℂ)) ⁻¹'
    sharp a from Set.ext fun w => (sector_iff ha b p w).symm]
  exact (measurable_sharp _).preimage (measurable_id'.add measurable_const)

private theorem sector_read (S : Finset Sweep.Site → ℝ) (ha : a ∈ Ioo 0 (π/2)) (b p : ℝ) :
    projected S b a p = inside S (sector b a p) 0 := by
  have h := inside_translate S _ (sector_iff ha b p) 0
  rw [zero_add] at h
  exact h

theorem projected_self (S : Finset Sweep.Site → ℝ) (hb : b ∈ Ioo 0 (π/2)) (p : ℝ) :
    projected S b b p = Lo S b p := by
  rw [projected,div_self (acute_sine hb).ne',mul_one]

theorem projected_mono (hs : StripEntropy S M) (hb : b ∈ Ioo 0 (π/2)) (hp : 0 < p)
    (ha : a ∈ Ioo 0 (π/2)) (hc : c ∈ Ioo 0 (π/2)) (hac : a ≤ c) :
    projected S b a p ≤ projected S b c p := by
  rw [sector_read S ha,sector_read S hc]
  apply inside_antitone hs.submod hs.site (sector_measurable hc _ _) (sector_measurable ha _ _)
  rintro z ⟨hy,hz⟩
  refine ⟨hy,?_⟩
  have hl := neg_lt_zero.mpr pi_div_two_pos
  by_cases hx : 0 ≤ z.re
  · have hv := cos_nonneg_of_mem_Icc ⟨(hl.trans ha.1).le,ha.2.le⟩
    exact (mul_nonpos_of_nonneg_of_nonpos hv hy.le).trans_lt
      (add_pos_of_nonneg_of_pos (mul_nonneg (acute_sine ha).le hx) (mul_pos hp (acute_sine hb)))
  have hm := monotoneOn_sin ⟨(hl.trans ha.1).le,ha.2.le⟩ ⟨(hl.trans hc.1).le,hc.2.le⟩ hac
  have hn := antitoneOn_cos ⟨ha.1.le,ha.2.le.trans (half_le_self pi_pos.le)⟩
    ⟨hc.1.le,hc.2.le.trans (half_le_self pi_pos.le)⟩ hac
  exact lt_of_le_of_lt (mul_le_mul_of_nonpos_right hn hy.le)
    (hz.trans_le (add_le_add_left (mul_le_mul_of_nonpos_right hm (le_of_not_ge hx)) _))

theorem projected_mass (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : b ∈ Ioo 0 (π/2)) (ha : a ∈ Ioo 0 (π/2)) :
    (∫ p in Ioi 0, projected S b a p) =
      (sin b / sin a)⁻¹ * (stripCeiling S / 2 * (1 - cos a) / sin a) := by
  unfold projected
  rw [integral_comp_mul_right_Ioi (Lo S a) 0 (div_pos (acute_sine hb) (acute_sine ha)),
    zero_mul,Near.mass hs hf he hK hh ha,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
