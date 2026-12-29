module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach.Definition
import Mathlib.Tactic.Linarith

/-! # Use a local buffer after recentering the test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump
open Arm.Slot (charge)
open Reach

variable {S : Finset Sweep.Site → ℝ} {b w l m h K : ℝ}

open Rim.Move (preimage_window)
open Flat.Force (rigid_charge)

variable {X A J Y E L : Set ℂ} {p : ℂ → ℂ}

/-- The centre and the local conditioning mask may use their own
boundary conventions. Only the buffer outside the centred box is
kept exactly as it appeared in the original chain. -/
theorem local_price (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : Front.Rigid p) (ha : Sweep.Window A) (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (hx : Sweep.Window X) (hl : Sweep.Window L) (he' : Sweep.Window E)
    (hxl : X ⊆ L) (hel : E ⊆ L) (hxe : Disjoint X E)
    (hfar : ∀ z ∈ L, p z ∉ Y)
    (hx' : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ X ↔ p z ∈ A)
    (heq : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ L → (z ∈ E ↔ p z ∈ J)) :
    charge S A J Y ≤ Arm.Buffer.price S X E (L \ (X ∪ E)) := by
  let D := (p ⁻¹' J \ L) ∪ E
  have hd : Sweep.Window D := ((preimage_window hp hj).sdiff hl).union he'
  have hD : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D ↔ p z ∈ J := by
    filter_upwards [heq] with z hz
    by_cases hu : z ∈ L
    · exact ⟨fun hm => hm.elim (fun hv => False.elim (hv.2 hu)) (hz hu).mp,
        fun hm => Or.inr ((hz hu).mpr hm)⟩
    exact ⟨fun hm => hm.elim And.left (fun hv => False.elim (hu (hel hv))),
      fun hm => Or.inl ⟨hm,hu⟩⟩
  rw [← rigid_charge hs.translate hp hx hd (preimage_window hp hy) ha hj hy
    hx' hD (.of_forall fun _ => Iff.rfl)]
  refine Arm.Buffer.upper hs.submod he hx he' (hl.sdiff (hx.union he')) hd
    (preimage_window hp hy) subset_union_right
    (disjoint_sdiff_self_right.mono_left subset_union_left) ?_
  refine disjoint_left.mpr fun z hz hm => ?_
  have hzL := hm.elim (fun ht => hxl ht) fun ht => ht.1
  rcases hz with (hh|hh)|hh
  · exact hh.2 hzL
  · exact hm.elim (fun ht => disjoint_left.mp hxe ht hh) fun h => h.2 (.inr hh)
  exact hfar z hzL hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short
end
