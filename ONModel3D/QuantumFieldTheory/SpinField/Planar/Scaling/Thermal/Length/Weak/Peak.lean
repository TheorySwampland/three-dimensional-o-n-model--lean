module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale

/-! Choose a single dyadic record of susceptibility divided by
the radius. Sliding controls the terminal ratio, independently of
the spacing of these records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical
open NonGaussian (betaChi)

variable {β : ℝ} {r s L : ℕ}

def quotient (β : ℝ) (r : ℕ) : ℝ := X β r / r

def Peak (β : ℝ) (i : ℕ) : Prop :=
  ∀ j ≤ i, quotient β (2^j) ≤ quotient β (2^i)

def scaleCost (L : ℕ) : ℝ := 2 * L * slidingConstant

theorem scaleCost_pos (hL : 1 ≤ L) : 0 < scaleCost L := by
  have hc := slidingConstant_pos
  unfold scaleCost
  positivity

theorem quotient_step (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) (ht : r ≤ s)
    (hu : s ≤ 2*L*r) : quotient β s ≤ scaleCost L * quotient β r := by
  have h₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₁ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr.trans ht)
  have hd := free_regular hb
  have h := sliding_of_reflection hd.reflection hd.symmetric hd.nonneg hr ht
  have hc := slidingConstant_pos
  have hx := positive hb r
  unfold quotient scaleCost
  calc
    _ = (s:ℝ) * (X β s / (s:ℝ)^2) := by field_simp
    _ ≤ (2*(L:ℝ)*r) * (slidingConstant * (X β r / (r:ℝ)^2)) :=
      mul_le_mul (by exact_mod_cast hu) h
        (div_nonneg (positive hb _).le (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp

theorem pick (hb : β ∈ Set.Ioc 0 betaChi) (hL : 1 ≤ L) (hs : L ≤ s) :
    ∃ i : ℕ, Peak β i ∧ L*2^i ≤ s ∧
      quotient β s ≤ scaleCost L * quotient β (2^i) := by
  have h : 1 ≤ s/L := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hs)
  let n := Nat.log 2 (s/L)
  have hl : L*2^n ≤ s := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hL).mp (Nat.pow_log_le_self _ (by omega))
  have hu : s ≤ 2*L*2^n := by
    have he := (Nat.div_lt_iff_lt_mul hL).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s/L))
    change s < 2^(n+1)*L at he
    exact he.le.trans_eq (by rw [pow_succ]; ring)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun j => quotient β (2^j)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ⟨i,fun j hj => hmax j (Finset.mem_range.mpr (by omega)),
    (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hin)).trans hl,?_⟩
  have hn : 2^n ≤ s := (Nat.le_mul_of_pos_left _ hL).trans hl
  exact (quotient_step hb (one_le_pow₀ one_le_two) hn hu).trans
    (mul_le_mul_of_nonneg_left (hmax n (Finset.mem_range.mpr (by omega))) (scaleCost_pos hL).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
