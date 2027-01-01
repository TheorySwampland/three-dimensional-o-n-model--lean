module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Verify

/-! The two-variable assembly is tested in its active input
and individually in each ordinary child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Initial (Tested)
open Slot (Local Mass)
open Support (Space Fiber)
open Cluster (Scheme)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {n m : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)

local notation "v" => r*(1/2+δ)
local notation "J" => Fin (Finset.card (free z S i))

theorem tested_active {T : Space F (v) r {z} →L[ℝ] ℝ} (ht : Tested T)
    (W : J → Mass F u) :
    Tested (T.comp (assembly g l η z S i W)) := by
  have hh := tested_attach g η l.edge (disjoint z S i) (stage_tested g η z S i ht)
  have hv := tested_left hh (blankRow g l η z S i W)
  let L := ((T.comp (stage g η z S i)).comp
    (Precision.Raise.attach g η l.edge (disjoint z S i))).comp
      (N.product.flip (blankRow g l η z S i W))
  exact deposit_tested (occupied z i).symm (T := L) hv

theorem tested_idle {T : Space F (v) r {z} →L[ℝ] ℝ} (ht : Tested T)
    (M : Space F (v) r {address z i}) :
    Gap.Array.Tested Tested (fun W => T (assembly g l η z S i W M)) := by
  intro W j
  let Y := deposit F (v) r (occupied z i).symm M
  let L := Precision.Raise.ordinary g l.small l.lattice (free z S i)
  let X := fun k => Support.toSingle r (W k)
  have hh := tested_right
    (tested_attach g η l.edge (disjoint z S i) (stage_tested g η z S i ht)) Y
  have ht' := Turn.tested_slot L η g.protect g.small hh X j
  have he (a : Mass F u) :
      (fun k => Support.toSingle r (update W j a k)) = update X j (Support.toSingle r a) := by
    funext k
    by_cases hk : k = j <;> simp [hk,X]
  have hz := Turn.tested_reindex (Support.single (F := F) (u := u) r) Support.measurable_single ht'
  obtain ⟨f,hf⟩ := hz
  refine ⟨f,fun a => ?_⟩
  simp only [assembly,ContinuousLinearMap.comp_apply,blankRow,he]
  exact hf _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
