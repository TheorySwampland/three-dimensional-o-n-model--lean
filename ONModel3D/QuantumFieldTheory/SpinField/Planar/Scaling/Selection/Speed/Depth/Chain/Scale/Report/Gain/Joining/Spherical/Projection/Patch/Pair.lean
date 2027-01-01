module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Union
import Mathlib.Tactic.Linarith

/-! Combine an outer word and a registered spherical graph. All
native centers and pole labels survive in the joint reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable {u : I → Space} {x : I} {f : Graph}

def pair (g f : Graph) : Bool → Graph := fun i => if i then f else g

abbrev union (g f : Graph) := pool (pair g f)

theorem measurable_union (f : Graph) : Measurable (fun g => union g f) := by
  refine measurable_pool.comp (show Measurable (fun g => pair g f) from ?_)
  refine measurable_pi_iff.mpr fun b => ?_
  cases b
  · exact measurable_id
  exact measurable_const

theorem union_cost (M : Model F) (s : ℝ) (g f : Graph) :
    M.price s (union g f) ≤ M.price s g * M.price s f := by
  refine (M.pool_price (pair g f) s).trans_eq ?_
  rw [Fintype.prod_bool]
  exact mul_comm ..

theorem union_protected (hg : M.Valid u s {x} g) (hf : M.Valid u s {x} f)
    (ha : Separated M g f) :
    (union g f).Protected M.guard F.ratio.val := by
  have hs (j) : M.Valid u s {x} (pair g f j) := by cases j; exact hg; exact hf
  intro i l hil
  obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
  obtain ⟨⟨k,l⟩,rfl⟩ := (position (pair g f)).surjective l
  by_cases he : j = k
  · subst k
    simp only [union,Graph.Separate,Graph.Enclosed,pool_point,pool_final,pool_hole]
    exact (hs j).2.1 (show i ≠ l by intro h'; subst l; exact hil rfl)
  left
  simp only [union,Graph.Separate,pool_point,pool_final]
  cases j <;> cases k
  · exact (he rfl).elim
  · exact ha i l
  · rw [add_comm,dist_comm]
    exact ha l i
  exact (he rfl).elim

theorem union_valid (hg : M.Valid u s {x} g) (hf : M.Valid u s {x} f)
    (ha : Separated M g f) : M.Valid u s {x} (union g f) := by
  have hs (j) : M.Valid u s {x} (pair g f j) := by cases j; exact hg; exact hf
  refine ⟨?_,union_protected hg hf ha,?_,?_,?_⟩ <;> intro i <;>
    obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
  · unfold union
    rw [pool_item]
    exact (hs j).1 i
  · simp only [union,pool_final,pool_point,pool_pole]
    exact (hs j).2.2.1 i
  · simp only [union,pool_item]
    exact (hs j).2.2.2.1 i
  simp only [union,pool_point,pool_final]
  exact (hs j).2.2.2.2 i

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
