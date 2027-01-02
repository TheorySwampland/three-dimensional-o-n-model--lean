module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Symmetric
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

/-! Centering the difference cancels the common variation of the even
middle factor. The two remaining derivatives are taken on the
unconjugated translation operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E} {x : ℝ → E} {y : E}
local notation "L₀" => 𝓝[≠] (0:ℝ)

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {C : ℝ → E →L[ℝ] E}

private theorem transpose (A B C : E →L[ℝ] E)
    (hc : ∀ x y, ⟪C x,y⟫ = ⟪x,C y⟫) (x y : E) :
    ⟪y,A (C (B.adjoint x))⟫ = ⟪x,B (C (A.adjoint y))⟫ := by
  rw [← adjoint_inner_left,← hc,adjoint_inner_right,real_inner_comm]

private theorem split_pair (x y : E) (t : ℝ)
    (hc : ∀ x y, ⟪C t x,y⟫ = ⟪x,C t y⟫) (he : C (-t) = C t) :
    center (fun p => ⟪y,A p (C p ((B p).adjoint x))⟫) t =
      ⟪y,center A t (C t ((B t).adjoint x))⟫ +
      ⟪x,center B t (C t ((A (-t)).adjoint y))⟫ := by
  simp only [center,he,_root_.smul_apply,_root_.sub_apply,real_inner_smul_right,
    inner_sub_right,smul_eq_mul]
  rw [transpose (A (-t)) (B t) (C t) hc,transpose (A (-t)) (B (-t)) (C t) hc]
  ring

theorem product (ha : ∀ z, HasDerivAt (fun t => A t z) (a z) 0)
    (hb : ∀ z, HasDerivAt (fun t => B t z) (b z) 0)
    (hc : Strong C (C 0)) (he : ∀ t, C (-t) = C t)
    (hs : ∀ᶠ t in L₀, ∀ x y, ⟪C t x,y⟫ = ⟪x,C t y⟫) (x y : E) :
    Symmetric (fun t => ⟪y,A t (C t ((B t).adjoint x))⟫)
      (⟪y,a (C 0 ((B 0).adjoint x))⟫ + ⟪x,b (C 0 ((A 0).adjoint y))⟫) := by
  have hu := (central ha).moving (hc.moving (adjoints hb x))
  have hv := (central hb).moving (hc.moving ((adjoints ha y).comp backward))
  refine (((tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) hu).add
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hv)).congr' ?_
  filter_upwards [hs] with t ht
  exact (split_pair (A := A) (B := B) x y t ht (he t)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
