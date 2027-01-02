module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Cells

/-! The level and the slot uniquely determine a genuine measured node or leaf, so its finite support has the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical
open Product (Spot bill)
open Network.Volume (diameter)
open Product (diameterAt)
open Experiment (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ}

theorem card_le (hm : 0 < m) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C > (0:ℝ), ∀ {I : Type} [Fintype I] (p : I → Spot) (d : I → ℕ) (t : ℝ),
      4 ≤ t → ∀ {L : Layout m} (A : Finset L.Index) (a : ℕ → ℝ),
      (∀ j, 0 < a j) → (∀ j, a (j+1) = a j * (width m:ℝ)) →
      (∀ x ∈ A, a (L.level x) ≤ H * diameterAt p ∧
        ∃ i, dist (axis (a (L.level x)) (L.slot x)) (p i).x ≤ H*a (L.level x) ∧
        (p i).size t (d i) ≤ H*a (L.level x)) →
      (A.card:ℝ) ≤ C * (bill p + Real.log t * (∑ i, d i : ℕ)) := by
  obtain ⟨C,hC,h⟩ := cells_le hm H hH
  refine ⟨C,hC,?_⟩
  intro I _ p d t ht L A a ha hr hA
  let f (x : L.Index) := (L.level x,L.slot x)
  have hf : Function.Injective f := fun _ _ he =>
    L.slot_unique (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [← card_image_of_injective A hf]
  refine h p d t ht (A.image f) a ha hr ?_
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact hA x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
