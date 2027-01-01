module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Tested

/-! The free packet is read in each of its ordinary positions,
with exactly the zero-site vacuum in the active record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Mass)
open Support (Fiber Space)
open Cluster (Scheme)
open Initial (Tested)
open Precision.Raise (child_free child_cover carry attach)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m))

local notation "B" => grid z S
local notation "v" => r*(1/2+δ)

def stage :=
  Precision.Raise.carry g η (packet H) (output m z) (child_cover S {z} ∅)

def build (Y : Fin (grid z S).card → Mass F u) :=
  stage g η z S (Precision.Raise.attach g η l.edge (child_free S {z} ∅)
    (N.product (Support.point η (Support.unit F (v) r (Register.support ∅)))
      ((Precision.Raise.ordinary g l.small l.lattice B).product η g.protect g.small
        (fun i => Support.toSingle r (Y i)))))

theorem raw_record (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (w : ↥S → A) :
    Precision.Raise.raw g η (packet H) l.edge (child_free S {z} ∅) l.small l.lattice
      (output m z) (child_cover S {z} ∅) d U (records H z S w) =
      build g l η z S (U ∘ w ∘ index z S) := by
  simp only [Precision.Raise.raw,records,Equiv.coe_fn_mk,unit]
  rfl

theorem tested {T : Space F (v) r {z} →L[ℝ] ℝ} (ht : Tested T) :
    Gap.Array.Tested Tested (fun Y => T (build g l η z S Y)) := by
  intro W j
  let Y := Support.point η (Support.unit F (v) r (Register.support ∅))
  let L := Precision.Raise.ordinary g l.small l.lattice B
  let X := fun k => Support.toSingle r (W k)
  have hg : Tested (T.comp (stage g η z S)) := Turn.tested_slot _ _ _ _ ht _ _
  have hh := tested_right (tested_attach g η l.edge (child_free S {z} ∅) hg) Y
  have ht' := Turn.tested_slot L η g.protect g.small hh X j
  have he (a : Mass F u) :
      (fun k => Support.toSingle r (update W j a k)) = update X j (Support.toSingle r a) := by
    funext k
    by_cases hk : k = j <;> simp [hk,X]
  obtain ⟨f,hf⟩ := Turn.tested_reindex (Support.single (F := F) (u := u) r) Support.measurable_single ht'
  refine ⟨f,fun a => ?_⟩
  simp only [build,he]
  exact hf _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
