module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.PeakPower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tail control by a power of the transfer operator -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped Matrix.Norms.L2Operator

/-- Away from the low-frequency window the scalar probe is close to its limit.
Inside that window the power of the positive contraction controls the remainder. -/
theorem aeval_test_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    (odd : Bool) {ε B κ r : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (htail : ∀ y : ℝ, B ≤ y → ‖probe odd y - last odd‖ ≤ ε) (hκ : 0 < κ)
    (hr : 1 ≤ r) (hlarge : 2 ≤ κ*r) (hband : 6*B ≤ κ*r) (x : E) :
    ‖(Polynomial.aeval A (test odd ⌊κ*r⌋₊) - last odd • 1) x‖ ≤
      (ε + 6*(mass+1)*Real.exp (-(⌊κ*r⌋₊ : ℝ))) * ‖x‖ +
        ((7*(mass+1) + ‖last odd‖)*Real.exp (8*B/κ)) * ‖(A^⌊r⌋₊) x‖ := by
  obtain ⟨a, ha, Φ, hnorm, hdiag⟩ := basis A hp hn
  let m : ℕ := ⌊κ*r⌋₊
  let n : ℕ := ⌊r⌋₊
  let smallBound := ε + 6*(mass+1)*Real.exp (-(m : ℝ))
  let probeBound := 7*(mass+1) + ‖last odd‖
  let largeBound := probeBound * Real.exp (8*B/κ)
  change ‖(Polynomial.aeval A (test odd m) - last odd • 1) x‖ ≤
    smallBound * ‖x‖ + largeBound * ‖(A^n) x‖
  let g i := (test odd m).eval (a i : ℂ) - last odd
  let low i := (m : ℝ) * (1 - a i) / (1 + a i) ≤ B
  let w i := if low i then 0 else g i
  let v i := if low i then g i / (a i : ℂ)^n else 0
  have hm := mass_pos
  have hsmallBound : 0 ≤ smallBound := by dsimp [smallBound]; positivity
  have hprobeBound : 0 ≤ probeBound := by dsimp [probeBound]; positivity
  have hlargeBound : 0 ≤ largeBound := by dsimp [largeBound]; positivity
  have hIcc (i : Fin (Module.finrank ℂ E)) : a i ∈ Set.Icc (0 : ℝ) (4/3) :=
    ⟨(ha i).1, (ha i).2.trans (by norm_num)⟩
  have hpow (i : Fin (Module.finrank ℂ E)) (hi : low i) :
      1 ≤ Real.exp (8*B/κ) * (a i)^n :=
    low_power_bound (ha i) hκ hr hB hlarge hband hi
  have hpos (i : Fin (Module.finrank ℂ E)) (hi : low i) : 0 < (a i)^n :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hpow i hi)) (Real.exp_pos _).le
  have hsmall (i : Fin (Module.finrank ℂ E)) : ‖w i‖ ≤ smallBound := by
    by_cases hi : low i
    · simpa only [w, ite_eq_left hi, norm_zero] using hsmallBound
    simp only [w, ite_eq_right hi]
    have herr := test_error odd m ((real_near (hIcc i)).trans (by norm_num : (1 : ℝ) ≤ 5/4))
    have hread : B ≤ (m : ℝ) * ((1 - a i) / (1 + a i)) := by
      have hread := le_of_not_ge hi
      simpa only [low, mul_div_assoc] using hread
    have htail' : ‖window odd m (a i : ℂ) - last odd‖ ≤ ε := by
      rw [window_real]
      exact htail _ hread
    calc
      ‖g i‖ = ‖((test odd m).eval (a i : ℂ) - window odd m (a i : ℂ)) +
          (window odd m (a i : ℂ) - last odd)‖ := by rw [sub_add_sub_cancel]
      _ ≤ 6*(mass+1)*Real.exp (-(m : ℝ)) + ε :=
        (norm_add_le _ _).trans (add_le_add herr htail')
      _ = smallBound := add_comm _ _
  have hlarge' (i : Fin (Module.finrank ℂ E)) : ‖v i‖ ≤ largeBound := by
    by_cases hi : low i
    swap
    · simpa only [v, ite_eq_right hi, norm_zero] using hlargeBound
    simp only [v, ite_eq_left hi, norm_div, norm_pow, Complex.norm_of_nonneg (ha i).1]
    apply (div_le_iff₀ (hpos i hi)).2
    calc
      ‖g i‖ ≤ probeBound :=
        (norm_sub_le _ _).trans (add_le_add (test_real_bound odd m (hIcc i)) le_rfl)
      _ ≤ probeBound * (Real.exp (8*B/κ) * (a i)^n) :=
        le_mul_of_one_le_right hprobeBound (hpow i hi)
      _ = largeBound * (a i)^n := (mul_assoc _ _ _).symm
  have hsplit (i : Fin (Module.finrank ℂ E)) : g i = w i + v i * (a i : ℂ)^n := by
    by_cases hi : low i
    · have hz : (a i : ℂ)^n ≠ 0 := by
        apply norm_pos_iff.mp
        simpa only [norm_pow, Complex.norm_of_nonneg (ha i).1] using hpos i hi
      simp only [w, v, ite_eq_left hi, div_mul_cancel₀ _ hz, zero_add]
    · simp only [w, v, ite_eq_right hi, zero_mul, add_zero]
  let S := Φ.symm (Matrix.diagonal w)
  let T := Φ.symm (Matrix.diagonal v)
  have hS : ‖S‖ ≤ smallBound := by
    rw [← hnorm S]
    dsimp only [S]
    rw [StarAlgEquiv.apply_symm_apply, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hsmallBound]
    exact hsmall
  have hT : ‖T‖ ≤ largeBound := by
    rw [← hnorm T]
    dsimp only [T]
    rw [StarAlgEquiv.apply_symm_apply, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hlargeBound]
    exact hlarge'
  have hconstant : Φ (last odd • (1 : E →L[ℂ] E)) = Matrix.diagonal (fun _ => last odd) := by
    rw [map_smul, map_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp [Pi.smul_def]
  have hoperator : Polynomial.aeval A (test odd m) - last odd • 1 = S + T * A^n := by
    apply Φ.injective
    rw [map_sub, map_add, map_mul, map_pow]
    change Φ (Polynomial.aeval A (test odd m)) - Φ (last odd • 1) = Φ S + Φ T * (Φ A)^n
    rw [← Polynomial.aeval_algHom_apply Φ, hconstant, hdiag, aeval_diagonal,
      Matrix.diagonal_sub, Matrix.diagonal_pow]
    dsimp only [S, T]
    rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext hsplit)
  rw [hoperator]
  change ‖S x + T ((A^n) x)‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add
    ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
