module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach

/-! The parent carrier of a single occupied child is the measured
union of its input and the independently placed free slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Packing (Grid)
open Precision.Raise (carry whole attach ordinary mix)
open Support (Space Fiber)
open Cluster (Scheme child child_output)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ γ : ℝ} {n m : ℕ}
    {X Y : Finset Site} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)

def deposit (F : Frame κ) (u r : ℝ) (he : X = Y) :=
  Start.includeCell F r (le_refl u) he.subset

theorem deposit_eq (he : X = Y) (d : ∀ X, Space F u r X) : deposit F u r he (d X) = d Y := by
  subst Y
  exact N.reindex_id _

theorem deposit_tested (he : X = Y) {T : Space F u r Y →L[ℝ] ℝ} (ht : Tested T) :
    Tested (T.comp (deposit F u r he)) := Turn.tested_reindex _ _ ht

local notation "v" => r*(1/2+δ)
local notation "B" => free z S i


def stage :=
  Precision.Raise.carry g η (packet g z i).1 (child_output z i).subset (covers z S i)

theorem stage_point (x : Fiber F (v) r (Register.support (child z i) ∪ B)) :
    stage g η z S i (Support.point η x) =
      Support.point η ((whole g (packet g z i).1 (child_output z i).subset (covers z S i)).assemble (fun _ => x)) := by
  rw [stage,Precision.Raise.carry_apply,Support.Layout.product_point]

theorem stage_tested {T : Space F (v) r {z} →L[ℝ] ℝ} (ht : Tested T) :
    Tested (T.comp (stage g η z S i)) :=
  Turn.tested_slot _ _ _ _ ht _ _

def blankRow (W : Fin (free z S i).card → Slot.Mass F u) :=
  (Precision.Raise.ordinary g l.small l.lattice B).product η g.protect g.small
    (fun j => Support.toSingle r (W j))

def assembly (W : Fin (free z S i).card → Slot.Mass F u) :
    Space F (v) r {address z i} →L[ℝ] Space F (v) r {z} :=
  (stage g η z S i).comp ((attach g η l.edge (disjoint z S i)).comp
    ((N.product.flip (blankRow g l η z S i W)).comp
      (deposit F (v) r (occupied z i).symm)))

theorem raw_record [Fintype A] (hi : i ∈ S)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)
    (w : ↥S → A) :
    raw g l η z S i d U (record z S i (packet g z i).1 hi w) =
      assembly g l η z S i (U ∘ w ∘ digit z S i)
        (d {address z i} (fun _ => w ⟨i,hi⟩)) := by
  let V := fun X => d X (fun _ => w ⟨i,hi⟩)
  change stage g η z S i (attach g η l.edge (disjoint z S i)
    (N.product (Precision.Raise.active g η (packet g z i).1 d (fun _ _ => w ⟨i,hi⟩))
      (blankRow g l η z S i (U ∘ w ∘ digit z S i)))) = _
  rw [active_single]
  exact congrArg (fun q => stage g η z S i (Precision.Raise.attach g η l.edge
    (disjoint z S i) (N.product q (blankRow g l η z S i (U ∘ w ∘ digit z S i)))))
    (deposit_eq (occupied z i).symm V).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
