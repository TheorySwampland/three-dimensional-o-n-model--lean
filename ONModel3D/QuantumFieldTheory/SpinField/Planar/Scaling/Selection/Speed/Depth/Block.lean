module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Reach
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Prefix
import Mathlib.Tactic.Ring

/-! A fixed-step comparison inside the available depth gives
exponential control between the two endpoints of a visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Real

theorem block {w : ℕ → ℝ} {K ρ : ℝ} {k n m : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hk : 0 < k) (hk' : K ≤ exp (ρ*k))
    (h : Nat.dist n m < reach (fun i => ∀ y, Nat.dist i y ≤ k → w i ≤ K * w y) n) :
    w m ≤ K * w n * exp (ρ * Nat.dist n m) ∧
      w n ≤ K * w m * exp (ρ * Nat.dist n m) := by
  let P (i : ℕ) := ∀ y, Nat.dist i y ≤ k → w i ≤ K * w y
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hP (j : ℕ) (hj : j ≤ Nat.dist n m) : P (atStep n m j) := by
    apply inside (n := n)
    rw [distance hj]
    exact hj.trans_lt h
  have hn : P n := by simpa only [start] using hP 0 (Nat.zero_le _)
  have hpath (j : ℕ) (hj : j ≤ Nat.dist n m) :
      w (atStep n m j) ≤ K * w n * exp (ρ*j) ∧
        w n ≤ K * w (atStep n m j) * exp (ρ*j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      let b := atStep n m j
      change w b ≤ K * w n * exp (ρ*j) ∧ w n ≤ K * w b * exp (ρ*j)
      by_cases hs : j ≤ k
      · have hm : Nat.dist n b ≤ k := (distance hj).le.trans hs
        have he : 1 ≤ exp (ρ*j) := one_le_exp_iff.mpr (mul_nonneg hρ.le (Nat.cast_nonneg _))
        exact ⟨((hP j hj) n (by rwa [Nat.dist_comm])).trans
          (le_mul_of_one_le_right (mul_nonneg hK₀ (hw n)) he),
          (hn b hm).trans (le_mul_of_one_le_right (mul_nonneg hK₀ (hw b)) he)⟩
      · let i := j-k
        let a := atStep n m i
        have hi : i < j := by dsimp [i]; omega
        have hi' := hi.le.trans hj
        have hab : Nat.dist b a ≤ k := (nearby hi.le hj).le.trans (by dsimp [i]; omega)
        have hba : w b ≤ K * w a := hP j hj a hab
        have haa : w a ≤ K * w b := hP i hi' b (by rwa [Nat.dist_comm])
        have hstep := ih i hi hi'
        have hj' : (k:ℝ) + i = j := by
          exact_mod_cast Nat.add_sub_of_le (show k ≤ j by omega)
        have hE : K * exp (ρ*i) ≤ exp (ρ*j) := by
          refine (mul_le_mul_of_nonneg_right hk' (exp_pos _).le).trans_eq ?_
          rw [← exp_add,← mul_add,hj']
        constructor
        · calc
            w b ≤ K * w a := hba
            _ ≤ K * (K * w n * exp (ρ*i)) := mul_le_mul_of_nonneg_left hstep.1 hK₀
            _ = (K * w n) * (K * exp (ρ*i)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hK₀ (hw n))
        · calc
            w n ≤ K * w a * exp (ρ*i) := hstep.2
            _ ≤ K * (K * w b) * exp (ρ*i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haa hK₀) (exp_pos _).le
            _ = (K * w b) * (K * exp (ρ*i)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hK₀ (hw b))
  simpa only [finish] using hpath (Nat.dist n m) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
