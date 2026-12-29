module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Tactic.Linarith

/-! The common placement preserves distances. Large boxes contain
every fixed finite test with a prescribed margin on each axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Pass

open Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {ω : Circle × ℂ} {i j : Sweep.Site}

theorem metric : ‖position ω i - position ω j‖ = ‖embed i - embed j‖ := by
  rw [Prior.Square.position_sub, map_sub]

theorem upper (k : Fin 2) :
    |(i k : ℝ) - j k| ≤ ‖position ω i - position ω j‖ := by
  rw [Prior.Square.position_sub]
  simpa only [Pi.sub_apply,Int.cast_sub] using Prior.Square.coordinate_le (i - j) k

theorem lower {d : ℝ} (h : d ≤ ‖position ω i - position ω j‖) :
    ∃ k : Fin 2, d/2 ≤ |(i k : ℝ) - j k| := by
  rw [Prior.Square.position_sub] at h
  have hm := h.trans (Prior.Square.embed_le _)
  simp only [Pi.sub_apply, Int.cast_sub] at hm
  by_contra! he
  linarith only [hm, he 0, he 1]

theorem margin (R : ℝ) (A : Finset Sweep.Site) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, ∀ i : Fin 2, |(x i : ℝ)| + 1000*R ≤ n := by
  refine A.eventually_all.mpr fun x _ => eventually_all.mpr fun i => ?_
  exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Pass
