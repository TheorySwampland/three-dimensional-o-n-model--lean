module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Chain

/-! A derivative through degree n is determined before composition
by a finite polynomial of degree n+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Finset FormalMultilinearSeries

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ} {p q : FormalMultilinearSeries ℝ E F} {φ ψ : FormalMultilinearSeries ℝ X E}

def trim (p : FormalMultilinearSeries ℝ E F) (m : ℕ) : FormalMultilinearSeries ℝ E F :=
  fun i => if i ≤ m then p i else 0

theorem trim_eq (hn : n ≤ m) : trim p m n = p n :=
  ite_eq_left hn

theorem trim_series (p : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    HasFPowerSeriesAt (trim p n).sum (trim p n) 0 :=
  ((trim p n).hasFiniteFPowerSeriesOnBall_of_finite (n := n+1)
    (fun _ hi => ite_eq_right (not_le.mpr hi))).hasFPowerSeriesAt

theorem derivative_eq (h : p (n+1) = q (n+1)) : p.derivSeries n = q.derivSeries n := by
  rw [add_comm n] at h
  simp only [derivSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply, changeOriginSeries,
    changeOriginSeriesTerm, h]

theorem composition_eq (hp : ∀ i ≤ n, p i = q i) (hφ : ∀ i ≤ n, φ i = ψ i) :
    p.comp φ n = q.comp ψ n := by
  ext z
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply, compAlongComposition_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [hp _ c.length_le]
  apply congrArg
  funext j
  rw [applyComposition, applyComposition, hφ _ (c.blocksFun_le j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end
