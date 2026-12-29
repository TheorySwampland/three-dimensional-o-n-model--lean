module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Peel
import Mathlib.Tactic.Linarith

/-! Both arms can be kept outside the local frame while an arbitrary
part of the four endpoints is read by the chain rule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge)
open Price (Shape Pole arc_price patch room tip turn turn_norm turn_pull turn_tip window_tip)

variable {S : Finset Sweep.Site → ℝ} {R r d v p p₀ C α t : ℝ}
    {A B T W : Set ℂ} {b : Prop} (g : Shape R r d b A B T)

include g in
private theorem circular (ht : Pole R r t) (hv : 1024*v ≤ d*r)
    (hw : W ⊆ B ∩ patch R r v) (ha : (W ∩ tip t v).Nonempty)
    {z : ℂ} (hz : z ∈ room |t| d) (hn : turn t z ∉ W ∩ tip t v) :
    turn t z ∈ B \ W ↔ R < ‖z‖ ∧ ‖z‖ < R+2*r := by
  have h₁ := (g.frame ht hz).1
  have h₂ := g.active ht hv (by
    obtain ⟨w,hw₁,hw₂⟩ := ha
    exact ⟨w,(hw hw₁).1,hw₂⟩) hz
  have h₃ : turn t z ∉ W := fun h => hn ⟨h,g.one_tip ht hv hz (hw h).2⟩
  rw [mem_sdiff,g.section_mem _ h₁,turn_norm]
  tauto

include g in
private theorem first_price (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C)
    (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r))
    (ht : Pole R r t) (hW : Sweep.Window W) (hw : W ⊆ B ∩ patch R r v) :
    charge S (A ∪ T) (B \ W) (W ∩ tip t v) ≤ C*p^α := by
  rcases (W ∩ tip t v).eq_empty_or_nonempty with h|h
  · rw [h,Price.Shape.empty_cost]
    exact mul_nonneg hC (Real.rpow_nonneg hp.1.le _)
  have h₀ := g.radius ht
  have hr := g.positive.trans_le h₀.1
  have hd := mul_le_mul_of_nonneg_left h₀.1 g.width.1.le
  have hP := turn_pull hS t
  have hX := hW.inter (window_tip t v)
  have hH := g.base.sdiff hW
  have hY := g.first.union g.last
  have hB : W ⊆ B := hw.trans inter_subset_left
  have h₁ : Disjoint (B \ W) (W ∩ tip t v) := disjoint_sdiff_left.mono_right inter_subset_left
  have h₂ : Disjoint (W ∩ tip t v) (A ∪ T) :=
    (disjoint_union_left.mpr ⟨g.left,g.right⟩).symm.mono_left (inter_subset_left.trans hB)
  have hfar : Disjoint (room |t| d) (turn t ⁻¹' (A ∪ T)) := by
    refine disjoint_left.mpr fun z hz hy => ?_
    have hz' := (g.frame ht hz).1.not_ge
    rcases hy with hy|hy
    · exact hz' ((g.start _ hy).trans (le_abs_self _))
    exact hz' (by linarith only [g.finish _ hy,neg_le_abs (turn t z).re])
  rw [Arm.Slot.charge_symm,Contact.rotated hP hX hH hY]
  refine arc_price hs he hl hp hr g.width (hv.trans hd)
    (hvp.trans (mul_le_mul_of_nonneg_left hd hp.1.le)) (hP.bounded hX)
    (hP.bounded hH) (hP.bounded hY) ?_ (h₁.preimage _) (h₂.preimage _) hfar ?_
  · exact fun z hz => (turn_tip t v z).mp hz.2
  have hm {z : ℂ} := circular g ht hv hw h (z := z)
  have ha := fun z (hz : z ∈ room |t| d) => abs_lt.mp (g.frame ht hz).2.2.1
  simp only [turn_norm] at ha
  rcases ht with ht|ht
  · right
    intro z hz hn
    rw [mem_preimage,hm hz hn,ht]
    have h' := (ha z hz).2
    exact and_iff_left (by linarith only [h',ht,g.positive])
  left
  intro z hz hn
  rw [mem_preimage,hm hz hn,ht]
  have h' := (ha z hz).1
  exact and_iff_right (by linarith only [h',ht,g.positive])

include g in
private theorem remove (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C)
    (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r))
    (ht : Pole R r t) (hW : Sweep.Window W) (hw : W ⊆ B ∩ patch R r v) :
    charge S (A ∪ T) (B \ W) W ≤ C*p^α +
      charge S (A ∪ T) (B \ (W \ tip t v)) (W \ tip t v) := by
  have hp' := first_price g hs he hS hl hp hC hv hvp ht hW hw
  have hw' : W ⊆ B := hw.trans inter_subset_left
  have hh := Arm.Slot.chain S (g.first.union g.last) (g.base.sdiff hW)
    (hW.inter (window_tip t v)) (hW.sdiff (window_tip t v))
  rw [show W ∩ tip t v ∪ (W \ tip t v) = W by ext; grind,
    show (B \ W) ∪ W ∩ tip t v = B \ (W \ tip t v) by ext; grind] at hh
  rw [hh]
  exact add_le_add hp' le_rfl

include g in
theorem ends (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C) (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r))
    (hW : Sweep.Window W) (hw : W ⊆ B ∩ patch R r v) :
    Arm.Slot.charge S (A ∪ T) (B \ W) W ≤ 4*(C*p^α) := by
  have hR := g.positive.trans_le g.inner
  have hX := add_pos hR (mul_pos two_pos g.positive)
  have h₁ : Pole R r R := .inl (abs_of_pos hR)
  have h₂ : Pole R r (-R) := .inl (by rw [abs_neg,abs_of_pos hR])
  have h₃ : Pole R r (R+2*r) := .inr (abs_of_pos hX)
  have h₄ : Pole R r (-(R+2*r)) := .inr (by rw [abs_neg,abs_of_pos hX])
  have peel (t : ℝ) {U : Set ℂ} (ht : Pole R r t) (hU : Sweep.Window U) (hUW : U ⊆ W) :=
    remove g hs he hS hl hp hC hv hvp ht hU (hUW.trans hw)
  have h₀ := peel _ h₁ hW Subset.rfl
  have ha := peel _ h₂ (hW.sdiff (window_tip R v)) sdiff_subset
  have hc := peel _ h₃ ((hW.sdiff (window_tip R v)).sdiff (window_tip (-R) v))
    (sdiff_subset.trans sdiff_subset)
  have hd := peel _ h₄ (((hW.sdiff (window_tip R v)).sdiff
    (window_tip (-R) v)).sdiff (window_tip (R+2*r) v))
    (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  have hrest : (((W \ tip R v) \ tip (-R) v) \ tip (R+2*r) v) \ tip (-(R+2*r)) v = ∅ := by
    ext z
    simp only [mem_sdiff,mem_empty_iff_false,iff_false]
    intro hz
    rcases (hw hz.1.1.1.1).2 with ((h|h)|h)|h
    · exact hz.1.1.1.2 h
    · exact hz.1.1.2 h
    · exact hz.1.2 h
    exact hz.2 h
  rw [hrest,Price.Shape.empty_cost] at hd
  linarith only [h₀,ha,hc,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
