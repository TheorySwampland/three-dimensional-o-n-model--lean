module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.End.Deduct
public import UniqueCFT.Entropy.Strip.Ceiling
import Mathlib.Tactic.Linarith

/-! Each moving profile has oscillation at most ten times the fixed
amplitude. A single comparison front therefore pays for both straight
ends independently of the strip width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {b L e y c t : ℝ} {f g : ℝ → ℝ}

private theorem compare_read (hs : StripEntropy S b) (hf : Measurable f)
    (hb : ∀ y ∈ Ioo 0 (4*L), |f y| ≤ 5*e)
    (hl : ∀ y ∈ Ioo 0 L, f y = c) (hy : y ∈ Ioo 0 L) :
    read S (10*e) L y ≤ Front.edgeRead S L f y := by
  let g := fun x => f x - c
  have hi : Shoulder.Corner.front (4*L) g ⊆ Shoulder.Corner.front (4*L) (step (10*e) L) := by
    rintro z ⟨hz,hx⟩
    refine ⟨hz,lt_of_le_of_lt (neg_le_neg ?_) hx⟩
    dsimp only [step,g]
    split_ifs with h
    · rw [hl _ ⟨hz.1,h⟩,sub_self]
    have hc := (abs_le.mp (hb y ⟨hy.1,by linarith only [hy.1,hy.2]⟩)).1
    linarith only [hc,hl y hy,(abs_le.mp (hb _ hz)).2]
  have ht (w : ℂ) : w + Complex.mk (-c) 0 ∈ Shoulder.Corner.front (4*L) f ↔
      w ∈ Shoulder.Corner.front (4*L) g := by
    simp only [Shoulder.Corner.front,mem_ofPred_eq,g,Complex.add_im,Complex.add_re,add_zero]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith only [h]
  have he := inside_translate S _ ht (Complex.mk 0 (-y))
  rw [show Complex.mk 0 (-y) + Complex.mk (-c) 0 = Complex.mk (-f y) (-y) by
    apply Complex.ext <;> simp [hl y hy]] at he
  exact (inside_antitone hs.submod hs.site (measurable_front _ (hf.sub measurable_const))
    (measurable_front _ (measurable_step _ _)) hi _).trans_eq he.symm

private theorem first_end (hs : StripEntropy S b) (hL : 0 < L) (hf : Measurable f)
    (hb : ∀ y ∈ Ioo 0 (4*L), |f y| ≤ 5*e)
    (hl : ∃ c, ∀ y ∈ Ioo (0:ℝ) L, f y = c) :
    fee S (10*e) L ≤ ∫ y in Ioo 0 (L/2), Front.edgeRead S L f y := by
  obtain ⟨c,hc⟩ := hl
  refine setIntegral_mono_on (integrable_read hs.site _ _ _ _)
    ((integrable_front hs.site _ hf).mono_set (Ioo_subset_Ioo_right (by linarith)))
    measurableSet_Ioo (fun y hy => compare_read hs hf hb hc ?_)
  exact Ioo_subset_Ioo_right (half_le_self hL.le) hy

private theorem last_end (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S) (hL : 0 < L)
    (hf : Measurable f) (hb : ∀ y ∈ Ioo 0 (4*L), |f y| ≤ 5*e)
    (hr : ∃ c, ∀ y ∈ Ioo (3*L) (4*L), f y = c) :
    fee S (10*e) L ≤ ∫ y in Ioo (7*L/2) (4*L), Front.edgeRead S L f y := by
  let g := fun y => f (4*L-y)
  have hg : Measurable g := hf.comp (measurable_const.sub measurable_id')
  obtain ⟨c,hc⟩ := hr
  have hb' (y : ℝ) (hy : y ∈ Ioo 0 (4*L)) : |g y| ≤ 5*e :=
    hb _ ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hc' (y : ℝ) (hy : y ∈ Ioo 0 L) : g y = c :=
    hc _ ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  refine (first_end hs hL hg hb' ⟨c,hc'⟩).trans_eq ?_
  have ht := intervalIntegral.integral_comp_sub_left (a := 0) (b := L/2)
    (Front.edgeRead S L f) (4*L)
  rw [sub_zero,show 4*L - L/2 = 7*L/2 by linarith,
    intervalIntegral.integral_of_le (half_pos hL).le,
    intervalIntegral.integral_of_le (show 7*L/2 ≤ 4*L by linarith)] at ht
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (integral_congr_ae (.of_forall (End.reflect hφ f L))).trans ht

theorem center (hs : StripEntropy S b) (hf : Inner.FlipInvariant S)
    (hs' : stripRate S (4*L) ≤ stripCeiling S) (hL : 0 < L)
    (hg : Front.Simple L e g) (ht : |t| ≤ e) :
    Front.total S L g t (3*L/2) ≤ stripCeiling S - 2*fee S (10*e) L := by
  have hm := Front.measurable_profile L hg.measurable t
  have hb (y : ℝ) (_ : y ∈ Ioo 0 (4*L)) : |Front.profile L g t y| ≤ 5*e := by
    rw [Front.profile,abs_neg]
    exact Front.translate_bound hg ht _
  have h := add_le_add (first_end hs hL hm hb (Front.flat_left hL hg t))
    (last_end hs hf hL hm hb (Front.flat_right hL hg t))
  rw [← two_mul] at h
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h).trans
    ((Front.balance hs hL hg t).le.trans hs'))

theorem reading (hs : StripEntropy S b) (he : ExteriorMonotone S) (hf : Inner.FlipInvariant S)
    (hs' : stripRate S (4*L) ≤ stripCeiling S) (hL : 0 < L) (hp : 0 < e)
    (hg : Front.Simple L e g) :
    Front.action S L e g + Front.action S L e (Front.turn g) ≤
      2*e*(2*stripCeiling S - 4*fee S (10*e) L) := by
  refine Front.action_le hs he hL hp hg fun t ht => ?_
  have ht' := (abs_lt.mpr ht).le
  have ht'' : |-t| ≤ e := by rwa [abs_neg]
  exact (add_le_add (center hs hf hs' hL hg ht') (center hs hf hs' hL hg.turn ht'')).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
