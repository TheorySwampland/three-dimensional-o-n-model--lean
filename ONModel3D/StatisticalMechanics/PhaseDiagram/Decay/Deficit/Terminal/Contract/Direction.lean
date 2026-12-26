module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial

/-! An admissible unit direction in low degree. Symmetrizing the untouched columns
gains a factorial, worth a half power for each slot beyond the first in a column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Symmetric Table.Partition

variable {r b m l v : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {L : (Fin b → V) → ℝ} {a : ℝ}

structure Direction (r : ℕ) (L : (Fin b → V) → ℝ) : Prop where
  low : 1 ≤ b
  high : b ≤ 3
  unit : size L ≤ 1
  symmetric : IsSymmetric L
  small : 2 ≤ b → ∃ j, OpBound j L ((r:ℝ)^(-150:ℝ))

def gain (b : ℕ) : ℝ := ((b:ℝ)-1)/2

theorem gain_range (hb : 1 ≤ b) (hb' : b ≤ 3) :
    0 ≤ gain b ∧ gain b ≤ 1 := by
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : (b:ℝ) ≤ 3 := by exact_mod_cast hb'
  unfold gain
  constructor <;> linarith

theorem Direction.sym (h : Direction r L) (hl : l ≤ r) :
    size (symmetrize (Table.Symmetric.power (I := Fin l) L)) ≤
      2^l / (l.factorial:ℝ)^(gain b) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl₁
  · have : IsEmpty (Fin 0 × Fin b) := inferInstance
    simp [size,symmetrize,Table.Symmetric.power]
  have h₀ : (0:ℝ) < l := Nat.cast_pos.mpr hl₁
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  let j : Fin b := ⟨0,h.low⟩
  have hop : 2 ≤ b → OpBound j L (1 * (l:ℝ)^(-100:ℝ)) := by
    intro hb
    obtain ⟨j',hj⟩ := h.small hb
    intro u t
    refine (hj.of_symmetric h.symmetric j u t).trans ?_
    have he := (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num :
      (-150:ℝ) ≤ -100)).trans (Real.rpow_le_rpow_of_nonpos h₀ (Nat.cast_le.mpr hl) (by norm_num))
    rw [one_mul]
    gcongr
  have h₁ := symmetric_power_le h.low h.high hl₁ h.symmetric h.unit j hop
  rw [one_pow,mul_one] at h₁
  exact h₁

theorem small_factorial (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 1 ≤ r) (hl : r ≤ 8*l) :
    (2:ℝ)^l / (l.factorial:ℝ)^a ≤ 48^l * (r:ℝ)^(-(a*l)) := by
  have h₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have h₁ : (r:ℝ)^l ≤ 24^l * (l.factorial:ℝ) := by
    refine (pow_le_pow_left₀ h₀.le (by exact_mod_cast hl : (r:ℝ) ≤ 8*l) _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (Table.pow_le_factorial l) (by positivity : 0 ≤ (8:ℝ)^l)).trans_eq ?_
    rw [← mul_assoc,← mul_pow]; norm_num
  have hf : (0:ℝ) < l.factorial := Nat.cast_pos.mpr l.factorial_pos
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ ha
  rw [← Real.rpow_natCast_mul h₀.le,Real.mul_rpow (by positivity) hf.le,mul_comm _ a] at h₂
  have h₃ := (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 24) (n := l)) ha').trans_eq (Real.rpow_one _)
  rw [Real.rpow_neg h₀.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (2:ℝ)^l)).trans_eq ?_
  rw [← mul_assoc,← mul_pow]; norm_num


theorem sym_cost (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 1 ≤ r) (hm : r ≤ 4*m)
    (hl : l ≤ m) (hv : m ≤ l + v) :
    (2:ℝ)^l / (l.factorial:ℝ)^a ≤ 48^m * (r:ℝ)^(-a*m+2*v) := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (m:ℝ) ≤ l+v := by exact_mod_cast hv
  have hv₀ : (0:ℝ) ≤ v := Nat.cast_nonneg _
  by_cases h : m ≤ 2*v
  · have h₂ : (m:ℝ) ≤ 2*v := by exact_mod_cast h
    have h₃ : (1:ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos _
    refine (div_le_self (by positivity) (Real.one_le_rpow h₃ ha)).trans ?_
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 48) _).trans ?_
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 48) hl).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr₁
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))
  refine (small_factorial ha ha' hr (by omega : r ≤ 8*l)).trans ?_
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 48) hl)
    (Real.rpow_le_rpow_of_exponent_le hr₁ (by nlinarith)) (by positivity) (by positivity)

theorem Direction.free (h : Direction r L) (hr : 1 ≤ r) (hm : r ≤ 4*m) (hm' : m ≤ r)
    (A : Finset (Slot m b)) :
    size (symmetrize (Table.Symmetric.power (I := Fin (spare A)) L)) ≤
      48^m * (r:ℝ)^(-gain b*m+2*#A) := by
  obtain ⟨h₁,h₂⟩ := gain_range h.low h.high
  obtain ⟨h₃,h₄⟩ := spare_bounds (A := A)
  exact (h.sym (h₃.trans hm')).trans (sym_cost h₁ h₂ hr hm h₃ h₄)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
