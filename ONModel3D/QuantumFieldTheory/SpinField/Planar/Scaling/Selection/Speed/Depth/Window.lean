module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Speed
import Mathlib.Tactic.Linarith

/-! The actual costs grow at an arbitrarily small exponential rate
over every fixed logarithmic window. This gives the square bounds
used by stationary comparisons on the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Real
open Meet (PositiveScale window)
open scoped Topology

/-- Every rule available eventually on the visits can be read
throughout the required two-sided logarithmic window. -/
def Reserve (l : Filter ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ P : ℕ → Prop, (∀ᶠ n in l, P n) → window w =o[l] fun n => (reach P n:ℝ)

variable {w : ℕ → ℝ} {l : Filter ℕ} {K ρ L : ℝ} {P : ℕ → Prop}
    (hw : PositiveScale l w) (hr : Reserve l w)

include hw hr

theorem Reserve.contains (hP : ∀ᶠ n in l, P n) (L : ℝ) :
    ∀ᶠ n in l, L * window w n < reach P n := by
  have hu := (hr P hP).const_mul_left (L+1)
  filter_upwards [hu.bound one_pos,hw.large] with n hn hlarge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul] at hn
  have hh := (le_abs_self _).trans hn
  rw [add_mul,one_mul] at hh
  linarith only [hlarge,hh]

theorem Reserve.all (hP : ∀ᶠ n in l, P n) (L : ℝ) :
    ∀ᶠ n in l, ∀ m, (Nat.dist n m : ℝ) ≤ L * window w n → P m := by
  filter_upwards [hr.contains hw hP L] with n hn m hm
  exact inside (Nat.cast_lt.mp (hm.trans_lt hn))

variable (h : Uniform l w K) (hK : 1 ≤ K) (hn : ∀ n, 0 ≤ w n)

include h hK hn

theorem Uniform.growth (hρ : 0 < ρ) (L : ℝ) :
    ∀ᶠ n in l, ∀ m, (Nat.dist n m : ℝ) ≤ L * window w n →
      w m ≤ K * w n * exp (ρ * Nat.dist n m) ∧ w n ≤ K * w m * exp (ρ * Nat.dist n m) := by
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually_ge_atTop K)).exists
  filter_upwards [hr.contains hw (h k) L] with n hi m hm
  exact block hn hK hρ hk hk' (Nat.cast_lt.mp (hm.trans_lt hi))

/-- Actual speed on the two-sided integer orbit used in the letter
comparison. The lower cutoff at zero is inactive in the tested window. -/
def onMesh (w : ℕ → ℝ) (n : ℕ) (j : ℤ) : ℝ := w ((n:ℤ)+j).toNat

theorem Uniform.cost {X : Type*} [NormedAddCommGroup X] (y : ℕ → ℤ → X)
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Reference.Compare.Cost l w (Reference.Compare.length y w m L) (onMesh w) := by
  let a := L * m
  have ha : 0 < a := mul_pos hL (Nat.cast_pos.mpr hm)
  let r := 1 / (2*a)
  have hh : 0 < r := one_div_pos.mpr (mul_pos two_pos ha)
  have he : 2*r*L*m ≤ 1 := by
    rw [mul_assoc (2*r),show (2*r)*(L*m) = r*(2*a) by unfold a; ring]
    exact (one_div_mul_cancel (mul_pos two_pos ha).ne').le
  refine Reference.Compare.cost hw hm hL hh.le he (zero_lt_one.trans_le hK) ?_
  filter_upwards [h.growth hw hr hK hn hh a] with n h' j hj
  rw [← mul_assoc] at hj
  have hd : Nat.dist n ((n:ℤ)+j).toNat ≤ j.natAbs := by unfold Nat.dist; omega
  have hd' := (Nat.cast_le (α := ℝ)).mpr hd
  rw [onMesh,abs_of_nonneg (hn _)]
  exact (h' _ (hd'.trans hj)).1.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hh.le))
    (mul_nonneg (zero_le_one.trans hK) (hn _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
