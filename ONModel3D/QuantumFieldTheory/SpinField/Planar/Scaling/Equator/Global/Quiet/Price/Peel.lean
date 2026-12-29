module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Place
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a single tip the condition differs from the circular disk
or its exterior precisely by the tested piece. All other tip pieces
can be kept in their current positions in the chain rule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Shape

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {R r d v p p₀ C α t : ℝ}
    {A B T W : Set ℂ} {b : Prop} (g : Shape R r d b A B T)

include g

private theorem circular (ht : Pole R r t) (hv : 1024*v ≤ d*r)
    (hw : W ⊆ endset B R r v) (ha : (W ∩ tip t v).Nonempty)
    {z : ℂ} (hz : z ∈ room |t| d) (hn : turn t z ∉ W ∩ tip t v) :
    turn t z ∈ T ∪ (B \ W) ↔ R < ‖z‖ ∧ ‖z‖ < R+2*r := by
  have h₁ := (g.frame ht hz).1
  have h₂ := g.active ht hv (by
    obtain ⟨w,hw₁,hw₂⟩ := ha
    exact ⟨w,(hw hw₁).1.1,hw₂⟩) hz
  have h₃ : turn t z ∉ W :=
    fun h => hn ⟨h,g.one_tip ht hv hz (hw h).2⟩
  have h₄ : turn t z ∉ T := fun h =>
    h₁.not_ge (by linarith only [g.finish _ h,neg_le_abs (turn t z).re])
  rw [mem_union,mem_sdiff,g.section_mem _ h₁,turn_norm]
  tauto

omit g in
private theorem empty_cost (S : Finset Sweep.Site → ℝ) (A B : Set ℂ) :
    charge S A B ∅ = 0 := by
  have he (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
    ext i
    simp [mem_sites Bornology.isBounded_empty]
  simp [charge,he,cmi]

theorem first_price (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C)
    (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r))
    (ht : Pole R r t) (hW : Sweep.Window W) (hw : W ⊆ endset B R r v) :
    charge S A (T ∪ (B \ W)) (W ∩ tip t v) ≤ C*p^α := by
  rcases (W ∩ tip t v).eq_empty_or_nonempty with h|h
  · rw [h,empty_cost]
    exact mul_nonneg hC (Real.rpow_nonneg hp.1.le _)
  have h₀ := g.radius ht
  have hr := g.positive.trans_le h₀.1
  have hd := mul_le_mul_of_nonneg_left h₀.1 g.width.1.le
  have hP := turn_pull hS t
  have hX := hW.inter (window_tip t v)
  have hH := g.last.union (g.base.sdiff hW)
  have hB : W ⊆ B := fun _ h => (hw h).1.1
  have h₁ : Disjoint (T ∪ (B \ W)) (W ∩ tip t v) :=
    (disjoint_union_left.mpr ⟨g.right.mono_right hB,disjoint_sdiff_left⟩).mono_right
      inter_subset_left
  rw [Arm.Slot.charge_symm,Contact.rotated hP hX hH g.first]
  refine arc_price hs he hl hp hr g.width (hv.trans hd)
    (hvp.trans (mul_le_mul_of_nonneg_left hd hp.1.le)) (hP.bounded hX)
    (hP.bounded hH) (hP.bounded g.first) ?_ (h₁.preimage _)
    ((g.left.symm.mono_left (inter_subset_left.trans hB)).preimage _) ?_ ?_
  · exact fun z hz => (turn_tip t v z).mp hz.2
  · exact disjoint_left.mpr fun _ hz hw =>
      (g.frame ht hz).1.not_ge ((g.start _ hw).trans (le_abs_self _))
  have hm {z : ℂ} := g.circular ht hv hw h (z := z)
  have ha := fun z (hz : z ∈ room |t| d) =>
    abs_lt.mp (g.frame ht hz).2.2.1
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

theorem remove (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C)
    (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r))
    (ht : Pole R r t) (hW : Sweep.Window W) (hw : W ⊆ endset B R r v) :
    charge S A (T ∪ (B \ W)) W ≤ C*p^α +
      charge S A (T ∪ (B \ (W \ tip t v))) (W \ tip t v) := by
  have hp' := g.first_price hs he hS hl hp hC hv hvp ht hW hw
  have hw' : W ⊆ B := fun _ h => (hw h).1.1
  have hh := Arm.Slot.chain S g.first (g.last.union (g.base.sdiff hW))
    (hW.inter (window_tip t v)) (hW.sdiff (window_tip t v))
  rw [show W ∩ tip t v ∪ (W \ tip t v) = W by ext; grind,
    show T ∪ (B \ W) ∪ W ∩ tip t v = T ∪ (B \ (W \ tip t v)) by ext; grind] at hh
  rw [hh]
  exact add_le_add hp' le_rfl

theorem ends (hs : Submodular S) (he : ExteriorMonotone S)
    (hS : TranslationInvariant S) (hl : Contact.Local S α p₀ C)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hC : 0 ≤ C)
    (hv : 1024*v ≤ d*r) (hvp : 128*v ≤ p*(d*r)) :
    charge S A (T ∪ (B \ endset B R r v)) (endset B R r v) ≤ 4*(C*p^α) := by
  have hR := g.positive.trans_le g.inner
  have hX := add_pos hR (mul_pos two_pos g.positive)
  have hw := window_endset g.base R r v
  have h₁ : Pole R r R := .inl (abs_of_pos hR)
  have h₂ : Pole R r (-R) := .inl (by rw [abs_neg,abs_of_pos hR])
  have h₃ : Pole R r (R+2*r) := .inr (abs_of_pos hX)
  have h₄ : Pole R r (-(R+2*r)) := .inr (by rw [abs_neg,abs_of_pos hX])
  have hb (t : ℝ) {W : Set ℂ} (ht : Pole R r t)
      (hW : Sweep.Window W) (hw : W ⊆ endset B R r v) :=
    g.remove hs he hS hl hp hC hv hvp ht hW hw
  have h₀ := hb _ h₁ hw Subset.rfl
  have ha := hb _ h₂ (hw.sdiff (window_tip R v)) sdiff_subset
  have hc := hb _ h₃ ((hw.sdiff (window_tip R v)).sdiff (window_tip (-R) v))
    (sdiff_subset.trans sdiff_subset)
  have hd := hb _ h₄ (((hw.sdiff (window_tip R v)).sdiff
    (window_tip (-R) v)).sdiff (window_tip (R+2*r) v))
    (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  rw [show (((endset B R r v \ tip R v) \ tip (-R) v) \ tip (R+2*r) v) \
    tip (-(R+2*r)) v = ∅ by unfold endset patch; ext; grind,empty_cost] at hd
  linarith only [h₀,ha,hc,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Shape
