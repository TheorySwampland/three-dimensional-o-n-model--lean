module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The order of extrapolation is chosen at the first power of
sixteen above the inverse aperture. Both error coefficients
then have explicit bounds in powers of the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

theorem extrapolation_order {r κ δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hκ : 0 < κ) (hδ : 0 ≤ δ) (hc : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ)) :
    ∃ n : ℕ, 0 < n ∧
      (2:ℝ)^n * (n:ℝ)^3 ≤ 16*r^(-κ) ∧
      (8*δ)^n ≤ r^(2+κ) := by
  classical
  have hr₁ : 1 ≤ r^(-κ) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hr hr' (neg_nonpos.mpr hκ.le)
  have hP : ∃ m : ℕ, r^(-κ) ≤ (16:ℝ)^(m+1) := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (r^(-κ)) (by norm_num : (1:ℝ) < 16)
    refine ⟨m,hm.le.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  let m := Nat.find hP
  let n := m+1
  have hn : r^(-κ) ≤ (16:ℝ)^n := Nat.find_spec hP
  have hm : (16:ℝ)^m ≤ r^(-κ) := by
    cases he : m with
    | zero => simpa only [pow_zero] using hr₁
    | succ k =>
      have hk : k < Nat.find hP := by change k < m; rw [he]; omega
      exact (lt_of_not_ge (Nat.find_min hP hk)).le
  refine ⟨n,Nat.succ_pos _,?_,?_⟩
  · have hN : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc
      _ ≤ (2:ℝ)^n * ((2:ℝ)^n)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 3) (by positivity)
      _ = (16:ℝ)^n := by rw [pow_right_comm (2:ℝ) n 3,← mul_pow]; norm_num
      _ ≤ 16*r^(-κ) := by rw [show n = m+1 from rfl,pow_succ,mul_comm _ (16:ℝ)]; gcongr
  · calc
      _ ≤ ((16:ℝ)^(-(2+κ)/κ))^n := pow_le_pow_left₀ (by positivity) hc _
      _ = ((16:ℝ)^n)^(-(2+κ)/κ) := by
        rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),
          mul_comm (-(2+κ)/κ)]
      _ ≤ (r^(-κ))^(-(2+κ)/κ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hn (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hκ.le)
      _ = r^(2+κ) := by
        rw [← Real.rpow_mul hr.le]
        congr 1
        field_simp [hκ.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
