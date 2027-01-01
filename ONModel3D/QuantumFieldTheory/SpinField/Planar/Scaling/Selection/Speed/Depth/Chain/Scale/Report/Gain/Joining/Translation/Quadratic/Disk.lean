module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same disk estimate controls the signed quadratic trial and all its normalized one-site atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem path_mem (hσ : |σ| ≤ 1) (ht : t ∈ ball (0:ℂ) (min δ 1)) :
    path σ t ∈ ball (0:ℂ) δ := by
  simp only [mem_ball,dist_zero_right,lt_min_iff] at ht ⊢
  exact lt_of_le_of_lt (path_norm hσ ht.2.le) ht.1

theorem disk (hσ : |σ| ≤ 1) (hd : Z.Disk δ K) : (trial σ Z).Disk (min δ 1) K where
  pos := lt_min hd.pos one_pos
  price := hd.price
  small := (mul_le_mul_of_nonneg_left (min_le_left ..) hd.price).trans hd.small
  smooth x a z hz :=
    ((hd.smooth x a).differentiableAt (isOpen_ball.mem_nhds (path_mem hσ hz))).comp
      z (path_analytic σ z).differentiableAt |>.differentiableWithinAt
  bound x a z hz := by
    have hu : ‖z‖ < min δ 1 := by simpa using hz
    refine (hd.bound x a _ (path_mem hσ hz)).trans ?_
    exact mul_le_mul_of_nonneg_left (path_norm hσ ((lt_min_iff.mp hu).2.le)) hd.price

theorem atom_formula (Z : Tilt A) (σ : ℝ) (i : Site) (x : ↥Z.zone → A) (t : ℂ) :
    Attach.atom (trial σ Z) t i x =
      σ * t * dslope (fun z => Vacuum.initial Z z i x) 0 (path σ t) := by
  let f := fun z => Vacuum.initial Z z i x
  change f (path σ t) / t = σ * t * dslope f 0 (path σ t)
  have hf : f 0 = 0 := by simp [f,Vacuum.initial,Z.zero]
  by_cases ht : t = 0
  · subst t
    simp
  apply (div_eq_iff ht).mpr
  have h := sub_smul_dslope f 0 (path σ t)
  rw [sub_zero,hf,sub_zero,smul_eq_mul] at h
  exact h.symm.trans (by rw [path]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end
