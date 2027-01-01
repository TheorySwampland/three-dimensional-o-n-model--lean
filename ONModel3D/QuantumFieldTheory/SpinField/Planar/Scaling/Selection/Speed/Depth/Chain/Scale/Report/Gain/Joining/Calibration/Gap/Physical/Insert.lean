module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block

/-! A local product inside the full parent layout can be read in
any sparse layout with the same physical positions and scales.
Equality on points is by equality of the marked nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem blank)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m : ℕ} {u t : ℝ} {η : Wide}
    (b : Block F m u t) {hA : 1 ≤ F.protect}
    {J : Type} [DecidableEq J] [Fintype J]

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

theorem insert {L : E →L[ℝ] ℝ} (hL : Initial.Tested L) (hp : Fan.Permutes η L)
    {f : J → I} (hf : Function.Injective f) {R : (J → E) → ℝ}
    (hr : Array.Tested Initial.Tested R)
    (he : ∀ x : J → W, ∃ y : W, R (fun j => point η (x j)) = L (point η y) ∧
      ∀ z, z ∈ nodes y.val ↔
        ∃ j, z ∈ (nodes (x j).val).image (act (Report.center (f j).val,tile F m 0))) :
    Array.Insert (b.test η hA L) (vacuum F u η) f R := by
  have hid : Array.Identifies (Initial.Tested (Ω := W)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  refine Array.verify hid (b.tested hA hL) hr hf ?_
  intro X hx hy
  have hw (i : I) : ∃ w : W, X i = point η w ∧ (i ∉ Set.range f → w = blank F u) := by
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨w,hw⟩ := hy j
      exact ⟨w,hw,fun h => (h ⟨j,rfl⟩).elim⟩
    exact ⟨blank F u,hx i h,fun _ => rfl⟩
  choose x h₁ h₂ using hw
  obtain ⟨y,hR,hn⟩ := he (x ∘ f)
  rw [funext h₁]
  change L (b.build η hA (fun i => point η (x i))) = R (fun j => point η ((x ∘ f) j))
  rw [b.point_build,hR]
  apply hp
  ext z
  rw [b.nodes_placed,hn]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block
end
