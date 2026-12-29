module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Vanishing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Two projections with disjoint ranges and a commuting time interval cannot both see a simple vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Borchers

open Set Filter Metric
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {Ω : H} {P Z : H →L[ℂ] H} {δ u t : ℝ}

theorem orthogonal (hv : ∀ s, V s Ω = Ω)
    (hu : ∀ x : H, (∀ t, V t x = x) → x = inner ℂ Ω x • Ω) {x y : H}
    (h : ∀ t, inner ℂ x (V t y) = 0) (hy : inner ℂ Ω y ≠ 0) :
    inner ℂ Ω x = 0 := by
  let N : Submodule ℂ H :=
    { carrier := {w | ∀ s, inner ℂ w (V s y) = 0}
      zero_mem' := by simp
      add_mem' := fun hu hv s => by rw [inner_add_left,hu,hv,add_zero]
      smul_mem' := fun c _ hw s => by rw [inner_smul_left,hw,mul_zero] }
  have hc : IsClosed (N : Set H) := by
    change IsClosed {w : H | ∀ s, inner ℂ w (V s y) = 0}
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have : CompleteSpace N := hc.completeSpace_coe
  have hm (s : ℝ) (w : H) (hw : w ∈ N) : V s w ∈ N := by
    intro r
    have he : V s (V (r-s) y) = V r y := by
      change (V s * V (r-s)) y = _
      rw [← V.add,add_sub_cancel]
    rw [← he,LinearIsometryEquiv.inner_map_map]
    exact hw _
  have hp : N.starProjection Ω ∈ N := Submodule.starProjection_apply_mem _ _
  have hf (s : ℝ) : V s (N.starProjection Ω) = N.starProjection Ω := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hm _ _ hp) ?_).symm
    intro w hw
    have he : V s (V (-s) w) = w := by
      change (V s * V (-s)) w = _
      rw [← V.add,add_neg_cancel,V.zero]
      rfl
    have hs : Ω - V s (N.starProjection Ω) = V s (Ω - N.starProjection Ω) := by
      rw [map_sub,hv]
    rw [hs,← he,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ (hm _ _ hw)
  have hx : inner ℂ (N.starProjection Ω) y = 0 := by
    have hh := hp 0
    rw [V.zero] at hh
    exact hh
  rw [hu _ hf,inner_smul_left] at hx
  have h₀ : inner ℂ Ω (N.starProjection Ω) = 0 := by
    exact (inner_eq_zero_symm.mp (by simpa using (mul_eq_zero.mp hx).resolve_right hy))
  have hh : N.starProjection Ω = 0 := (hu _ hf).trans (by rw [h₀,zero_smul])
  have he := Submodule.starProjection_inner_eq_zero (K := N) Ω x h
  rwa [hh,sub_zero] at he

theorem projection_zero (hp : IsStarProjection P) :
    inner ℂ Ω (P Ω) = 0 ↔ P Ω = 0 := by
  have hi : P (P Ω) = P Ω := DFunLike.congr_fun hp.isIdempotentElem.eq Ω
  rw [← inner_self_eq_zero (𝕜 := ℂ) (x := P Ω),
    ← P.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    hp.isSelfAdjoint.star_eq,hi]

include ha in
theorem independent (hv : ∀ s, V s Ω = Ω)
    (hu : ∀ x : H, (∀ t, V t x = x) → x = inner ℂ Ω x • Ω)
    (hδ : 0 < δ) (hΩ : ‖Ω‖ = 1) (hP : IsStarProjection P) (hZ : IsStarProjection Z)
    (hc : ∀ t : ℝ, |t| < 2*δ → Commute P (translate V t Z))
    (hp : P * Z = 0) (hn : P Ω ≠ 0) : Z Ω = 0 := by
  by_contra hz
  apply hn
  exact (projection_zero hP).mp (orthogonal hv hu
    (vanishing ha hv hδ hΩ hP hZ hc hp) ((projection_zero hZ).not.mpr hz))

end Borchers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
