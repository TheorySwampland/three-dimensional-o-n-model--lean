module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Probe

/-! Certify the heat stencil by any finite list of ordinary
derivatives. The measured function is prescribed only on the
positive unit interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction

open Heat Set

theorem stencil {n : ℕ} {B : ℝ} {f : ℝ → ℝ} (F : ℕ → ℝ → ℝ)
    (hf : EqOn f (F 0) (Icc 0 1))
    (hd : ∀ k < n+3, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (F k) (F (k+1) x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖F (n+2) x‖ ≤ B) :
    Probe n B f := by
  have he (k : ℕ) (hk : k < n+3) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      derivWithin (F k) (Icc 0 1) x = F (k+1) x :=
    (hd k hk x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hc (j k : ℕ) (hk : k+j < n+3) : ContDiffOn ℝ (j:ℕ) (F k) (Icc 0 1) := by
    induction j generalizing k with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun x hx => (hd k (by omega) x hx).continuousAt.continuousWithinAt
    | succ j ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      exact ⟨fun x hx => (hd k (by omega) x hx).differentiableAt.differentiableWithinAt,
        by simp,(ih (k+1) (by omega)).congr (fun x hx => he k (by omega) x hx)⟩
  have hi (k : ℕ) (hk : k ≤ n+2) :
      EqOn (iteratedDerivWithin k f (Icc 0 1)) (F k) (Icc 0 1) := by
    induction k with
    | zero => simpa only [iteratedDerivWithin_zero] using hf
    | succ k ih =>
      intro x hx
      have ih' := ih (by omega)
      rw [iteratedDerivWithin_succ,derivWithin_congr ih' (ih' hx)]
      exact he k (by omega) x hx
  refine ⟨?_,fun x hx => ?_⟩
  · simpa only [Nat.cast_succ] using!
      (hc (n+1+1) 0 (by omega)).congr hf
  · rw [hi (n+2) le_rfl hx]
    exact hb x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction
