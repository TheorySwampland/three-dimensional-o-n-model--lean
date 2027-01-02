module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order
import Mathlib.Tactic.Linarith

/-! Admission and the complete state are independent of the numbering of a graph. Both assertions retain its original placement in the chosen exterior chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (inventory reorder_of_inventory)
open QFTInfra.Foundation (Point)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U : ℝ}
    {v : View F c r} {M : Spherical.Projection.Registration.Model F} {g f : Graph}

theorem admitted (hg : Away v M U 2 g) (he : inventory g = inventory f) :
    Away v M U 2 f := by
  obtain ⟨e,h⟩ := reorder_of_inventory he
  have h₁ (i) : g.word.2 i = f.word.2 (e i) := congrArg Prod.fst (h i)
  have h₂ (i) : g.pole i = f.pole (e i) := congrArg Prod.snd (h i)
  have hs := mul_inv_cancel₀ M.radius_pos.ne'
  have hv := Graph.valid_perm e h₁ h₂ (hg.full.valid hs)
  refine ⟨⟨⟨hv.2.1,hv.2.2.1,fun i => (Mixed.Pocket.radius_bound hv i).trans hs.le⟩,
    hv.1,hv.2.2.2.1⟩,Graph.clearance_perm e h₁ h₂ hg.clear,?_,two_pos,diameter v f⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  simpa only [Graph.point,h₁,h₂] using hg.remote i

theorem legal (hf : Fit F) (hg : Away v M U 2 g) :
    Legal F.protect F.ratio.val (g.place v.axis).2 := by
  refine hg.full.safety.legal ?_ (Graph.span hf M.spacing).1 hf.one F.ratio_ge v.norm_axis
  intro i
  linarith only [hg.clear i,dist_nonneg (x := g.point i) (y := -v.axis)]

theorem state_order [Fintype κ] (b : Book κ) (L : Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ)) (hf : Fit F) (hg : Away v M U 2 g)
    (he : inventory g = inventory f) :
    g.state v.axis b L D F = f.state v.axis b L D F := by
  obtain ⟨e,h⟩ := reorder_of_inventory he
  exact Graph.state_perm b L D e (fun i => congrArg Prod.fst (h i))
    (fun i => congrArg Prod.snd (h i)) hf (legal hf hg) (legal hf (admitted hg he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
