module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Scale
import Mathlib.Tactic.Abel

/-! An ungrouped template series and a point series with their respective physical delays yield the same weighted equation. The normalization row has no extra delay. -/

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

variable (t f g D e N) (k : ℕ) (Y : ℤ → K × W)
    {P Z : ℤ → K}

local notation "R" => rest t f g D

theorem row
    (hp : ∀ n, HasSum (fun j => Channel.coefficient t f g D j
      (Y (n+offset k (j+1))).1) (P n))
    (hz : ∀ n, HasSum (fun j : ℕ => g ((R^j) (e (Y (n+offset k j)).2))) (Z n)) :
    Laurent.Solves (offset k) (kernel t f g D e N) Y
      (fun n => ((Y n).1 - P n + Z n,N (Y n).1)) := by
  intro n
  have h₁ := hz n
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,pow_zero,
    show offset k 0 = 0 by simp [offset],add_zero] at h₁
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,
    show offset k 0 = 0 by simp [offset],add_zero,kernel_zero]
  have he : ((Y n).1 - P n + Z n,N (Y n).1) -
      ((Y n).1 + g (e (Y n).2),N (Y n).1) =
      ContinuousLinearMap.inl ℝ K W (Z n - g (e (Y n).2) - P n) := by
    change (_,_) - (_,_) = (Z n - g (e (Y n).2) - P n,(0:W))
    exact Prod.ext (by simp only [Prod.fst_sub]; abel) (sub_self _)
  rw [he]
  refine ((ContinuousLinearMap.inl ℝ K W).hasSum (h₁.sub (hp n))).congr_fun fun j => ?_
  rw [kernel_succ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
