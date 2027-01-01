module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Component

/-! Distinct exterior outputs have disjoint fine inputs. Varying one of them changes a single position of the parent test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme site castMap)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)

include g in
theorem separate (hT : Packet H T) (c : Choice m H S T) {i k : ↥T} (h : k ≠ i) :
    Disjoint (c i).val.1 (c k).val.1 := by
  refine Turn.Draw.disjoint_of_apart (v := (c i).val.2) (w := (c k).val.2)
    g.geometry (mem_choices.mp (c i).property).2.1.1
    (mem_choices.mp (c k).property).2.1.1 ?_
  rw [Turn.Draw.output_choice,Turn.Draw.output_choice]
  exact (Register.apart_iff g.geometry.positive.le).mpr
    (hT.apart _ i.property _ k.property (fun he => h (Subtype.ext he.symm)))

theorem row_update (hT : Packet H T) (c : Choice m H S T) (i : ↥T)
    (hX : X ∈ (c i).val.1) (x : Row F u r) (M : Space F u r X) :
    rows g η P c (update x X M) =
      update (rows g η P c x) i.val (contribution g η P (c i) (update x X M)) := by
  funext Z
  by_cases he : Z = i.val
  · subst Z
    rw [Function.update_self,rows_apply]
  rw [Function.update_of_ne he]
  unfold rows
  split
  · rename_i hZ
    refine contribution_local g η P _ (fun Y hY => Function.update_of_ne ?_ _ _)
    intro hy
    subst Y
    exact disjoint_left.mp (separate g hT c (k := ⟨Z,hZ⟩)
      (fun he' => he (congrArg Subtype.val he'))) hX hY
  rfl

theorem pull (hP : Stable P) (hT : Packet H T) (c : Choice m H S T)
    {f : Row F u r → ℝ} (hf : Test T f) : Test (assemble c) (fun x => f (rows g η P c x)) := by
  refine ⟨fun _ _ he => congrArg f (rows_local g η P c he),fun x X hX => ?_⟩
  obtain ⟨i,hX⟩ := Turn.Draw.mem_assemble.mp hX
  simp only [row_update g η P hT c i hX]
  exact contribution_measured g η P hP (c i) x hX (hf.tested _ _ i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
