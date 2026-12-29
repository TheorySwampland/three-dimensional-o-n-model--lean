module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Axis

/-! The normalized coarse difference is an average of the normalized
fine differences, with a separate contribution from the value error
at the shared sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Finset

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype I] in
private theorem stencil_smul (b : ℕ) (w : List I) (C : ℝ) (F : (I → ℤ) → E) (z : I → ℤ) :
    stencil b w (fun y => C • F y) z = C • stencil b w F z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => simp only [stencil,ih,Finset.smul_sum]

omit [Fintype I] in
private theorem normalized_stencil (b k : ℕ) (w : List I) (G : (I → ℤ) → E) (z : I → ℤ) :
    (b:ℝ)^w.length • normalized b k (fun y => G (b • y)) w z =
      stencil b w (normalized b (k+1) G w) (b • z) := by
  unfold normalized
  rw [strideDiff_dilate,strideDiff_stencil,stencil_smul,smul_smul,pow_succ,mul_pow]
  rw [mul_comm ((b:ℝ)^w.length)]

omit [Fintype I] in
theorem normalized_forward {b : ℕ} (hb : 0 < b) (k : ℕ)
    (w : List I) (F : (I → ℤ) → E) (i : I) (z : I → ℤ) :
    fwdDiff (axis i) (normalized b k F w) z = mesh b k • normalized b k F (i :: w) z := by
  have hp : (0:ℝ) < (b:ℝ)^k := pow_pos (Nat.cast_pos.mpr hb) _
  simp only [fwdDiff,normalized,← smul_sub,strideDiff,one_nsmul,List.length_cons,pow_succ',
    mesh,smul_smul,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

omit [Fintype I] in
theorem normalized_bound {b : ℕ} (hb : 0 < b) (k : ℕ) (w : List I)
    (F : (I → ℤ) → E) (z : I → ℤ) {C : ℝ}
    (h : ‖difference w F z‖ ≤ C*(mesh b k)^w.length) :
    ‖normalized b k F w z‖ ≤ C := by
  have hp : (0:ℝ) < ((b:ℝ)^k)^w.length := pow_pos (pow_pos (Nat.cast_pos.mpr hb) _) _
  rw [normalized,norm_smul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  rw [mesh,inv_pow,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]

theorem normalized_refine {b : ℕ} (hb : 0 < b) (k : ℕ) (w : List I)
    (F G : (I → ℤ) → E) (z : I → ℤ) {ε η : ℝ}
    (hE : ∀ y, ‖y-z‖ ≤ w.length → ‖G (b • y)-F y‖ ≤ ε)
    (hG : ∀ y, ‖y-b • z‖ ≤ (b:ℝ)*w.length →
      ‖normalized b (k+1) G w (b • z)-normalized b (k+1) G w y‖ ≤ η) :
    ‖normalized b (k+1) G w (b • z)-normalized b k F w z‖ ≤
      η + ((b:ℝ)^k)^w.length*((2:ℝ)^w.length*ε) := by
  let U := normalized b (k+1) G w
  let V := normalized b k (fun y => G (b • y)) w
  let D := (b:ℝ)^w.length
  have hD : 0 < D := pow_pos (Nat.cast_pos.mpr hb) _
  have e : D • (U (b • z)-V z) =
      stencil b w (fun y => U (b • z)-U y) (b • z) := by
    rw [smul_sub,stencil_sub,stencil_const]
    exact congrArg (fun y => D • U (b • z)-y) (normalized_stencil b k w G z)
  have h₁ : ‖U (b • z)-V z‖ ≤ η := by
    apply le_of_mul_le_mul_left _ hD
    calc
      _ = ‖D • (U (b • z)-V z)‖ := by rw [norm_smul,Real.norm_of_nonneg hD.le]
      _ = ‖stencil b w (fun y => U (b • z)-U y) (b • z)‖ := congrArg norm e
      _ ≤ _ := norm_stencil_le b w _ _ hG
  have h₂ : ‖V z-normalized b k F w z‖ ≤ ((b:ℝ)^k)^w.length*((2:ℝ)^w.length*ε) := by
    dsimp only [V,normalized]
    rw [← smul_sub,← strideDiff_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (norm_strideDiff_le 1 w _ z (fun y hy => ?_))
      (by positivity)
    exact hE y (by simpa only [Nat.cast_one,one_mul] using hy)
  have htri : ‖U (b • z)-normalized b k F w z‖ ≤
      ‖U (b • z)-V z‖+‖V z-normalized b k F w z‖ := by
    simpa only [dist_eq_norm] using dist_triangle (U (b • z)) (V z) (normalized b k F w z)
  exact htri.trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
