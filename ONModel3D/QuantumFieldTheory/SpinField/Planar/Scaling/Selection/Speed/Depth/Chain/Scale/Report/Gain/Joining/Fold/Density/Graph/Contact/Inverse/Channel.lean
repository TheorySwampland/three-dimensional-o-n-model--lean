module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Memory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Periodic
import Mathlib.Tactic.Abel

/-! Remove the fixed point contribution from the physical trajectory. The resulting bounded trajectory is homogeneous, fixed by the positive self-adjoint step and orthogonal to itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

variable (h : Channel t f g D e q) (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ)
    (k : ℕ) (U : ℤ → H) (z : ℤ → W)
    (hb : ∃ C, ∀ n, ‖U n‖ ≤ C)
    (hu : ∀ n, U n = t (U (n-k)) - e (z n))

include h hp hb hu

theorem fixed (n : ℤ) : t (U n) = U n := by
  let Y (i : ℤ) := t (U i) - U i
  have hY : ∃ C, ∀ i, ‖Y i‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨‖t‖*C+C,fun i => (norm_sub_le ..).trans ?_⟩
    exact add_le_add ((t.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))) (hC i)
  have hr (i : ℤ) : Y i = t (Y (i+ -(k:ℤ))) := by
    have he : t (e (z i)) = e (z i) :=
      DFunLike.congr_fun h.fixed (z i)
    unfold Y
    rw [← sub_eq_add_neg,hu i,map_sub,map_sub,he]
    abel
  have hi := Exterior.fixed h.adjoint hp (-(k:ℤ)) Y hY hr n
  apply sub_eq_zero.mp
  change Y n = 0
  refine inner_self_eq_zero.mp (show ⟪Y n,Y n⟫_ℝ = 0 from ?_)
  calc
    ⟪Y n,Y n⟫_ℝ = ⟪Y n,t (U n) - U n⟫_ℝ := rfl
    _ = 0 := by rw [inner_sub_right,← h.adjoint,hi,sub_self]

theorem zero (hi : ∀ w, N (g (e w)) = 0 → w = 0)
    (hn : ∀ n, N (g (U n)) = 0) :
    ∀ n, U n = 0 ∧ z n = 0 := by
  have hv (n : ℤ) : U n = 0 := by
    obtain ⟨w,hw⟩ := h.exhaust _ (fixed h hp k U z hb hu n)
    rw [hw,hi w (hw ▸ hn n),map_zero]
  intro n
  refine ⟨hv n,h.injective ?_⟩
  have he := hu n
  rw [hv,hv,map_zero,zero_sub] at he
  rw [map_zero]
  exact neg_eq_zero.mp he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
