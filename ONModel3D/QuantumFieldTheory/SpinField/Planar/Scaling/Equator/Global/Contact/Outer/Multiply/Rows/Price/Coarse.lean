module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Left

/-! Summing the spectator coordinates of a finite law commutes with
left redraw. The resulting total variation can only decrease. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Finset MeasureTheory Redraw
open Equator.Plane.Bridge (Config)
open Recovery.Block.Variation (cell measurable_cell)

variable {U V W I : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq I]

def coarseRight (π : V → W) (p : U × V → ℝ) (x : U × W) : ℝ :=
  ∑ y ∈ fiber π x.2, p (x.1,y)

omit [Fintype W] in
theorem redrawLeft_coarseRight (a : U → I) (w : U → ℝ) (π : V → W) (p : U × V → ℝ) :
    redrawLeft a w (coarseRight π p) = coarseRight π (redrawLeft a w p) := by
  funext x
  simp only [redrawLeft,mass,coarseRight]
  rw [Finset.sum_comm (s := fiber a (a x.1)) (t := fiber π x.2),Finset.mul_sum]

theorem coarseRight_left_error (a : U → I) (w : U → ℝ) (π : V → W) (p : U × V → ℝ) :
    (∑ x, |coarseRight π p x - redrawLeft a w (coarseRight π p) x|) ≤
      ∑ x, |p x - redrawLeft a w p x| := by
  let e (x : U × V) := p x - redrawLeft a w p x
  calc
    _ = ∑ x : U, ∑ y, |∑ z ∈ fiber π y, e (x,z)| := by
      simp only [redrawLeft_coarseRight,Fintype.sum_prod_type,coarseRight,Finset.sum_sub_distrib,e]
    _ ≤ ∑ x : U, ∑ y, ∑ z ∈ fiber π y, |e (x,z)| :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => sum_fiberwise univ π (fun z => |e (x,z)|)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

omit [Fintype U] [Fintype W] [DecidableEq I] in
theorem joint_coarseRight (μ : Measure Config) [IsFiniteMeasure μ] (r : Config → U)
    {g : Config → V} (hg : Measurable g) (π : V → W) :
    coarseRight π (fun x => μ.real (cell r x.1 ∩ cell g x.2)) =
      fun x => μ.real (cell r x.1 ∩ cell (π ∘ g) x.2) := by
  funext x
  have hm : MeasurableSet (g ⁻¹' (↑(fiber π x.2) : Set V)) :=
    hg (fiber π x.2).finite_toSet.measurableSet
  have he : g ⁻¹' (↑(fiber π x.2) : Set V) = cell (π ∘ g) x.2 := by
    ext σ
    simp [cell]
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict (cell r x.1))
    (f := g) (fiber π x.2) (fun y _ => measurable_cell hg y)
  change (∑ y ∈ fiber π x.2, (μ.restrict (cell r x.1)).real (cell g y)) =
    (μ.restrict (cell r x.1)).real (g ⁻¹' (↑(fiber π x.2) : Set V)) at h
  rw [measureReal_restrict_apply hm,he] at h
  simpa only [coarseRight,measureReal_restrict_apply (measurable_cell hg _),Set.inter_comm] using h

theorem left_coarsen (μ : Measure Config) [IsFiniteMeasure μ]
    (r : Config → U) {g : Config → V} (hg : Measurable g) (π : V → W) (a : U → I) :
    Entry.left μ r (π ∘ g) a ≤ Entry.left μ r g a := by
  unfold Entry.left
  rw [← joint_coarseRight μ r hg π]
  exact coarseRight_left_error a _ π _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
