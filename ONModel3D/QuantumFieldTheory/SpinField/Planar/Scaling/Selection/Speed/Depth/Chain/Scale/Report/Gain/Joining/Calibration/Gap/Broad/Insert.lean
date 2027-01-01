module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Array

/-! A local product inside the full parent layout can be read in
any sparse layout with the same physical positions and scales.
Equality on points is by equality of the marked nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem blank)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m : ℕ} {u t : ℝ} {η : Wide}
    {v : ℝ} (p : Buffer F m u v t) (a : Packing.Grid m) {hA : 1 ≤ F.protect}
    {J : Type} [DecidableEq J] [Fintype J]

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

theorem insert {L : E →L[ℝ] ℝ} (hL : Initial.Tested L) (hp : Fan.Permutes η L)
    {f : J → I} (hf : Function.Injective f) {R : (J → E) → ℝ}
    (hr : Array.Tested Initial.Tested R)
    (he : ∀ x : I → W, ∃ y : W, R (fun j => point η (x (f j))) =
        L (if allowed (v := v) a x then point η y else 0) ∧
      (allowed (v := v) a x →
      ∀ z, z ∈ nodes y.val ↔
        ∃ j, z ∈ (nodes (x (f j)).val).image (act (Report.center (f j).val,size (F := F) a (f j).val)))) :
    Array.Insert (p.test a η hA L) (vacuum F u η) f R := by
  have hid : Array.Identifies (Initial.Tested (Ω := W)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  refine Array.verify hid (p.tested a hA hL) hr hf ?_
  intro X hx hy
  have hw (i : I) : ∃ w : W, X i = point η w ∧ (i ∉ Set.range f → w = blank F u) := by
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨w,hw⟩ := hy j
      exact ⟨w,hw,fun h => (h ⟨j,rfl⟩).elim⟩
    exact ⟨blank F u,hx i h,fun _ => rfl⟩
  choose x h₁ h₂ using hw
  obtain ⟨y,hR,hn⟩ := he x
  rw [funext h₁]
  change L (p.build a η hA (fun i => point η (x i))) = R (fun j => point η (x (f j)))
  rw [p.point_build,hR]
  by_cases hh : allowed (v := v) a x
  swap
  · rw [ite_eq_right hh,ite_eq_right hh]
  rw [ite_eq_left hh,ite_eq_left hh]
  apply hp
  ext z
  rw [p.nodes_placed a x hh,hn hh]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      exact ⟨j,hi⟩
    rw [h₂ i h] at hi
    obtain ⟨v,hv,_⟩ := mem_image.mp hi
    obtain ⟨k,_⟩ := Mark.Tree.mem_nodes.mp hv
    exact Fin.elim0 k
  rintro ⟨j,hj⟩
  exact ⟨f j,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer
end
