module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Lens
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Result

/-! The shell and the marked shell at radius one are bounded linear averages on test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

omit [DecidableEq V] in
theorem mass_lens : Lens (fun f => mass J h f 1) where
  add hf hg := shell_add hf hg _
  scale c _ _ := shell_const_mul c _ _
  bound := by
    refine ⟨vacuum J h 1,vacuum_nonneg _,?_⟩
    intro t _ f hf hu
    refine abs_shell_le hf fun σ => hu _ ?_
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp [norm_joined]

theorem through_lens (hJ : ∀ x y, 0 ≤ J x y) (i j : V) :
    Lens (fun f => through J h f i j 1) where
  add hf hg := Pair.through_add hf hg _ _ _
  scale c _ hf := Pair.through_const_mul hf c _ _ _
  bound := by
    refine ⟨openPath J h i j 1,openPath_nonneg hJ _ _ _,?_⟩
    intro t _ f hf hu
    have he (c : ℝ) : through J h (fun _ => c) i j 1 = c * openPath J h i j 1 := by
      change _ = c * through J h (fun _ => 1) i j 1
      simpa only [mul_one] using Pair.through_const_mul (J := J) (h := h)
        (continuous_const (y := (1:ℝ))) c i j 1
    have hl := through_mono (h := h) hJ (f := fun _ => -t) continuous_const hf
      (fun y hy => (abs_le.mp (hu y hy)).1) i j
    have hr := through_mono (h := h) hJ hf (g := fun _ => t) continuous_const
      (fun y hy => (abs_le.mp (hu y hy)).2) i j
    rw [he,neg_mul] at hl
    rw [he] at hr
    exact abs_le.mpr ⟨hl,hr⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
