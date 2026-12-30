module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Group

/-! Compute each block report in its own frame. Observing a
word of such reports at a coarser scale gives exactly the sensor
obtained from the stacked private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open StatisticalMechanics
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine combine_assoc child)
open Carrier.Tier (coarse)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A F : Type} [Fintype A] [Fintype F] {n m g l : ℕ}

theorem sensor_eq {P Q : Sensor A 0 l} (h : ∀ σ i, P.read σ i = Q.read σ i) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext fun σ => funext (h σ)

theorem toWidth (h : combine g n = m) (l : ℕ) : combine g (combine n l) = combine m l :=
  (combine_assoc ..).symm.trans (congrArg (fun x => combine x l) h)

def grouping (h : combine g n = m) (P : Sensor A 0 (combine n l)) :
    Sensor (Word A g) 0 (combine m l) := castWidth (grouped P g) (toWidth h l)

def row (P : Sensor F 0 l) (K : Word F n → Law A) := coarse (grouped P n) K

theorem row_stack (P : Sensor F 0 l) (K : Word F n → Law A) (h : combine g n = m) :
    row P (stack h K) = grouping h (row P K) :=
  sensor_eq (stack_read P K h)

theorem same_input (P : Sensor F 0 l) (h : combine g n = m) :
    Same (grouping h (grouped P n)) (grouped P m) := by
  subst m
  exact (same_group_group P g n rfl (toWidth (g := g) (n := n) rfl l)).symm

private def zeroSite : ↥(box 0) := ⟨0,by simp [Critical.mem_box_norm]⟩

private theorem only (i : ↥(box 0)) : i = zeroSite := by
  apply Subtype.ext
  exact norm_eq_zero.mp (le_antisymm (by simpa using Critical.mem_box_norm.mp i.property)
    (norm_nonneg i.val))

theorem same_unit (h : combine 0 n = n) (P : Sensor A 0 (combine n l)) :
    Same (grouping h P) P := by
  intro i
  let u : A ≃ Word A 0 := ⟨fun a _ => a,fun w => w zeroSite,fun _ => rfl,
    fun w => funext fun d => congrArg w (only d).symm⟩
  refine (Matching.of_equiv u (fun σ a => ?_)).symm
  change _ = ∏ d, (P.read σ (child 0 i d)).mass a
  rw [Fintype.prod_eq_single zeroSite]
  · simp [child,zeroSite,Stress.Fixed.Construction.Mesh.Root.Block.width]
  exact fun d hd => (hd (only d)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
