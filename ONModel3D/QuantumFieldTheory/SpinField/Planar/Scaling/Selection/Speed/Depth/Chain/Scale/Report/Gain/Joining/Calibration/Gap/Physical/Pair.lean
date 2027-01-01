module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Change

/-! Read the paired child product by the same uncompressed row
used for the one-site variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical

open Network Network.Flow Finset Function
open Slot (Mass point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m n k : ℕ} {u t : ℝ} {η : Wide}
    {hA : 1 ≤ F.protect} {hu : u < 1/2} {L : Mass F u →L[ℝ] ℝ}
    {J : Type} [DecidableEq J] [Fintype J]

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

theorem pulls (P : Placement.Layout F u u n) (hL : Initial.Tested L) :
    Array.Tested Initial.Tested (L ∘ P.product η hA hu) := by
  obtain ⟨T,hT⟩ := hL
  intro X i
  simp only [comp_apply,hT]
  exact Initial.product_tested _ _ _ _ _ _ _

theorem paired (b : Block F m u t) (P : Placement.Layout F u u n)
    (H : Placement.Layout F u u k) (e : Fin n ≃ J ⊕ Unit) {f : J → I} {g : Fin k → I}
    (h : Located P H e f g) (hf : Injective f) (hg : Injective g)
    (hd : ∀ j i, f j ≠ g i) (hL : Initial.Tested L) (hp : Fan.Permutes η L) :
    Array.Insert (b.test η hA L) (vacuum F u η) (Sum.elim f g)
      (Array.join e (H.product η hA hu) (L ∘ P.product η hA hu)) := by
  have ht (t : E → ℝ) (ht : Initial.Tested t) : Array.Tested Initial.Tested
      (t ∘ H.product η hA hu) := by
    obtain ⟨T,hT⟩ := ht
    intro X i
    simp only [comp_apply,hT]
    exact Initial.product_tested _ _ _ _ _ _ _
  refine b.insert hL hp (Array.inject hf hg hd)
    (Array.tested_join e _ (pulls P hL) ht) (fun x => ?_)
  refine ⟨joint P H e x,?_,joint_nodes P H e f g h x⟩
  change L (P.product η hA hu (Array.assemble e (fun j => point η (x (.inl j)))
    (H.product η hA hu (fun i => point η (x (.inr i)))))) = _
  rw [H.product_point η hA hu (fun i => x (.inr i)),joint,← P.product_point η hA hu]
  refine congrArg L (congrArg (P.product η hA hu) (funext fun i => ?_))
  unfold Array.assemble
  cases e i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical
end
