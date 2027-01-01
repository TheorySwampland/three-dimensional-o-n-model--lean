module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Scale

/-! The reflected label is valid on the reflected support, and
a safe reading point may be transported by the same involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Reflected

open Network Network.Flow
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open Atlas (Space Cell)
open Registration (Model)
open scoped Classical

variable {κ I : Type} {F : Frame κ} {M : Model F} {D B s : ℝ}
    {q : I → Space} {S : Finset I} {g : Graph} {w : Space} {n : ℕ}

theorem protect (h : g.Protected D B) : g.mirror.Protected D B := by
  intro i j hij
  change Fin g.word.1 at i j
  simpa only [Graph.Separate,Graph.Enclosed,final,point,hole,Atlas.flip_dist] using
    (show g.Separate D B i j ∨ g.Enclosed D B i j ∨ g.Enclosed D B j i from h hij)

theorem internal (h : g.Internal D B) : g.mirror.Internal D B := by
  intro i
  change Fin g.word.1 at i
  change D * g.mirror.finalScale B i ≤ dist (g.mirror.point i) (-Atlas.flip (g.pole i))
  rw [final,point,← Atlas.flip_neg,Atlas.flip_dist]
  exact h i

theorem clearance (h : g.Clearance D B w) :
    g.mirror.Clearance D B (Atlas.flip w) := by
  intro i
  change Fin g.word.1 at i
  rw [final,point,← Atlas.flip_neg,Atlas.flip_dist]
  exact h i

theorem small (h : ∀ i, D * g.finalScale B i ≤ 1) :
    ∀ i, D * g.mirror.finalScale B i ≤ 1 := by
  intro i
  change Fin g.word.1 at i
  rw [final]
  exact h i

theorem valid (hg : M.Valid q s S g) :
    M.Valid (Atlas.flip ∘ q) s S g.mirror := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hg
  refine ⟨tuned h₁,protect h₂,internal h₃,?_,?_⟩
  · intro i
    change Fin g.word.1 at i
    change (Graph.mirrorItem (g.word.2 i)).marks ≠ 0 →
      QFTInfra.Foundation.radius (Graph.mirrorItem (g.word.2 i)).center ≤ 2
    rw [Graph.mirror_marks,Graph.mirror_center,radius_reflect]
    exact h₄ i
  intro i
  change Fin g.word.1 at i
  obtain ⟨x,hx,he⟩ := h₅ i
  refine ⟨x,hx,?_⟩
  rw [Function.comp_apply,point,final,Atlas.flip_dist]
  exact he

theorem cells {T : Finset (Cell n)} (hg : M.Valid Cell.center s T g) :
    M.Valid Cell.center s (T.image Cell.mirror) g.mirror := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := valid hg
  refine ⟨h₁,h₂,h₃,h₄,fun i => ?_⟩
  obtain ⟨x,hx,he⟩ := h₅ i
  exact ⟨x.mirror,Finset.mem_image_of_mem _ hx,by rw [Cell.center_mirror]; exact he⟩

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
