module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Room.Geometry
import Mathlib.Tactic.Linarith

/-! Read the two endpoint patches in order. The second room is
untouched by the first reading, so both charges use the same straight
test at one sixteenth of the main radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {X H P : Set ℂ}
    {r s : ℝ} {q : ℂ → ℂ}

private theorem stage {W : Set ℂ} (hw : Sweep.Window W) (hx : Sweep.Window X)
    (hxw : X ⊆ W) (hp : Sweep.Window P) (hw' : Disjoint W P)
    (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hq : Front.Rigid q) (ha : ∀ z ∈ X, q z ∈ bar r s)
    (hb : ∀ z, q z ∈ bottom (6*r/5) (4*r) → z ∉ (W \ X) ∪ P)
    (hu : ∀ z, q z ∈ top (6*r/5) (4*r) → z ∈ X ∪ (W \ X) ∧ z ∉ P)
    (hr : r ≤ 6*r/5) (hs' : s ≤ 4*r) :
    cost S W X P ≤ one S (6*r/5) (4*r) r s := by
  have hh := hw.sdiff hx
  have h := pay hs he ht hq hx hh hp
    (disjoint_left.mpr fun _ hx hv => hv.2 hx) (hw'.mono_left hxw)
    (fun {_} hz => ha _ hz) hb hu hr hs'
  rw [show X ∪ (W \ X) = W by grind] at h
  exact h

theorem price_le (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    {r s : ℝ} (hr : 0 < r) (_hs' : 0 < s) (hu : s ≤ r/1024)
    {V : Set ℂ} (hv : Sweep.Window V) (ha : V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r}) :
    cost S (base r) (record r s) (square r ∪ V) ≤
      2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*s) := by
  have hp := (window_square r).union hv
  have hw : Disjoint (base r) (square r ∪ V) := by
    apply disjoint_left.mpr
    intro z hz hd
    exact hd.elim (fun h => hz.1.not_gt h.2.1)
      (fun h => (ha h).elim hz.2.1.asymm hz.2.2.1.asymm)
  have h₀ : first r s ⊆ base r := inter_subset_left.trans (record_subset _ _)
  have h₁ : second r s ⊆ base r \ first r s :=
    fun _ hz => ⟨record_subset _ _ hz.1,hz.2⟩
  have hr' : r/16 ≤ 6*(r/16)/5 := by linarith only [hr]
  have he' : 2*s ≤ 4*(r/16) := by linarith only [hr,hu]
  have hleft := stage (window_base r) (window_first r s) h₀ hp hw hs he ht
    (west_rigid r) (first_bar hr hu) (west_bottom ha hr sdiff_subset)
    (west_top ha hr) hr' he'
  have hright := stage ((window_base r).sdiff (window_first r s)) (window_second r s)
    h₁ hp (hw.mono_left sdiff_subset) hs he ht (north_rigid r)
    (second_bar hr hu) (north_bottom ha hr (sdiff_subset.trans sdiff_subset))
    (north_top ha hr hu) hr' he'
  have hrest : (base r \ first r s) \ second r s = base r \ record r s := by
    unfold second
    have hpart : first r s ⊆ record r s := inter_subset_left
    ext z
    simp only [mem_sdiff]
    grind
  rw [two_mul]
  refine le_trans ?_ (add_le_add hleft hright)
  unfold cost
  rw [hrest]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room
