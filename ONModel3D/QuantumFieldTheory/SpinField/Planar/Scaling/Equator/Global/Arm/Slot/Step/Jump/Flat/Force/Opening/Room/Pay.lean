module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import Mathlib.Tactic.Linarith

/-! One endpoint of the observation is charged inside a rigid room.
The bottom is already conditioned. The other half of the room is clear
of the remote set, so the exterior comparison pays for it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {X H P : Set ℂ}
    {r s : ℝ} {q : ℂ → ℂ}

private theorem preimage_window (hq : Front.Rigid q) {A : Set ℂ} (ha : Sweep.Window A) :
    Sweep.Window (q ⁻¹' A) := by
  obtain ⟨v,u,hu⟩ := hq
  rw [funext hu]
  refine ⟨ha.measurable.preimage (measurable_const.add (rotation u).continuous.measurable),?_⟩
  obtain ⟨N,hN⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨N + ‖v‖,?_⟩
  intro z hz
  have h₁ := norm_sub_le (v + rotation u z) v
  rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at h₁
  exact h₁.trans (add_le_add (hN _ hz) le_rfl)

theorem pay (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hq : Front.Rigid q) (hx : Sweep.Window X) (hh : Sweep.Window H) (hp : Sweep.Window P)
    (hxw : Disjoint X H) (hxp : Disjoint X P)
    (ha : X ⊆ q ⁻¹' bar r s)
    (hb : ∀ z, q z ∈ bottom (6*r/5) (4*r) → z ∉ H ∪ P)
    (hu : ∀ z, q z ∈ top (6*r/5) (4*r) → z ∈ X ∪ H ∧ z ∉ P)
    (hr : r ≤ 6*r/5) (hs' : s ≤ 4*r) :
    average S (X ∪ H) - average S H +
      (average S (H ∪ P) - average S ((X ∪ H) ∪ P)) ≤ one S (6*r/5) (4*r) r s := by
  let Y := q ⁻¹' bar r s
  let J := q ⁻¹' bottom (6*r/5) (4*r)
  let K := q ⁻¹' (top (6*r/5) (4*r) \ bar r s)
  let T := (q ⁻¹' top (6*r/5) (4*r)) \ X
  have ht' := (preimage_window hq (window_top (6*r/5) (4*r))).sdiff hx
  have hy := preimage_window hq (window_bar r s)
  have hj := preimage_window hq (window_bottom (6*r/5) (4*r))
  have hk := preimage_window hq ((window_top (6*r/5) (4*r)).sdiff (window_bar r s))
  have h₁ : Disjoint Y J := disjoint_left.mpr fun _ h h' => h.2.1.not_gt h'.2
  have h₂ : Disjoint Y K := disjoint_left.mpr fun _ h h' => h'.2 h
  have h₃ : T ⊆ H := fun z hz => (hu z hz.1).1.resolve_left hz.2
  have h₄ : Disjoint (H ∪ P) (X ∪ J) := by
    refine disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨hxw.symm,hxp.symm⟩,
      disjoint_union_left.mpr ⟨?_,?_⟩⟩
    · exact disjoint_left.mpr fun z hz hz' => hb z hz' (Or.inl hz)
    exact disjoint_left.mpr fun z hz hz' => hb z hz' (Or.inr hz)
  have h₅ : Disjoint X T := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hw := Buffer.reverse he hx hj (hh.union hp) (h₁.mono_left ha) h₄
  have hh' := Buffer.forward hs hx ht' hh h₃ hxw
  have hj' : Disjoint J T := disjoint_left.mpr fun _ h h' => not_le_of_gt (show (q _).im < 0 from h.2) h'.1.2
  have heq : Y ⊆ X ∪ J ∪ T := by
    intro z hz
    by_cases h : z ∈ X
    · exact Or.inl (Or.inl h)
    have hyz : q z ∈ top (6*r/5) (4*r) :=
      ⟨⟨hz.1.trans_le hr, by rw [abs_of_nonneg hz.2.1]; exact hz.2.2.trans_le hs'⟩,hz.2.1⟩
    exact Or.inr ⟨hyz,h⟩
  have hcomp := Step.compare hs he hx hy hj ht' hj hk (h₁.mono_left ha) h₅
    hj' h₁ h₂ ha heq (Subset.refl _) (fun z hz => ⟨hz.1,fun hx => hz.2 (ha hx)⟩)
  rw [show X ∪ (H ∪ P) = X ∪ H ∪ P by rw [union_assoc]] at hw
  rw [add_comm]
  refine (add_le_add hw hh').trans (hcomp.trans_eq ?_)
  exact rigid_price ht hq hy hj hk (window_bar ..) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (.of_forall fun _ => Iff.rfl)
      (.of_forall fun _ => Iff.rfl) (.of_forall fun _ => Iff.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room
