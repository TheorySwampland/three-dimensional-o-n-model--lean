module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Period
public import UniqueCFT.Geometry.Pulse.Short.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-width changes with geometrically increasing heights. Both
sides are changed by the same amount, independently of the initial
profile. Only the physical distance from the endpoints is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse.Short

variable {ε m ρ K L x : ℝ}

/-- Parameters are fixed before the length of the word is chosen. -/
structure Sweep (ε m ρ K : ℝ) : Prop where
  fraction : 0 < ε
  slow : ε ≤ 1
  shoulder : 0 < m
  width : 0 < ρ
  dyadic : ∃ r : ℤ, ρ = 2 * 2 ^ r
  narrow : ρ ≤ ε
  offset : ρ ≤ m * ε / 8
  lip : 4 * K * ρ ≤ m
  positive : 1 ≤ K
  large : 4 * m ^ 2 / ε + 2 * m ≤ K

namespace Sweep

theorem choose (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m) :
    ∃ ρ K, Sweep ε m ρ K := by
  let K := 1 + (4 * m ^ 2 / ε + 2 * m)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨r, hr, _⟩ := exists_mem_Ico_zpow
    (show 0 < min ε (min (m * ε / 8) (m / (4 * K))) / 2 by positivity)
    (by norm_num : (1 : ℝ) < 2)
  have hh : 2 * (2 : ℝ)^r ≤ min ε (min (m * ε / 8) (m / (4 * K))) := by
    linarith only [hr]
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hh
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  exact ⟨2 * 2 ^ r, K, he, he', hm, by positivity, ⟨r, rfl⟩, h₁, h₃,
    (le_div_iff₀' (by positivity)).mp h₄,
    le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left zero_le_one⟩

def radius (m : ℝ) (n : ℕ) : ℝ := m * 2 ^ n

theorem radius_succ (m : ℝ) (n : ℕ) : radius m (n + 1) = 2 * radius m n := by
  rw [radius, radius, pow_succ]
  ring

theorem height_succ (n : ℕ) : height (n + 1) = 4 * height n := by
  rw [height, height, pow_succ]
  ring

variable (b : Sweep ε m ρ K)

include b in
theorem base (n : ℕ) : m ≤ radius m n :=
  le_mul_of_one_le_right b.shoulder.le (one_le_pow₀ one_le_two)

include b in
theorem radius_pos (n : ℕ) : 0 < radius m n := b.shoulder.trans_le (b.base n)

def ramp (L m K : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  gate (radius m n / 4) (K * height n) (depth L x - 3 * radius m n / 4)

include b in
theorem ramp_bound (L : ℝ) (n : ℕ) (x : ℝ) : ramp L m K n x ≤ K * height n :=
  gate.le (div_pos (b.radius_pos n) (by norm_num))
    (mul_nonneg (zero_le_one.trans b.positive) (height_pos _).le) _

include b in
theorem ramp_full (n : ℕ) (hx : radius m n ≤ depth L x) : ramp L m K n x = K * height n :=
  gate.full (div_pos (b.radius_pos n) (by norm_num)) _ (by linarith only [hx])

include b in
theorem ramp_zero (n : ℕ) (hx : depth L x ≤ 3 * radius m n / 4) :
    ramp L m K n x = 0 :=
  gate.zero (div_pos (b.radius_pos n) (by norm_num)) _ (sub_nonpos.mpr hx)

include b in
theorem ramp_lip (L : ℝ) (n : ℕ) (x y : ℝ) :
    |ramp L m K n x - ramp L m K n y| ≤ height n / ρ * |x - y| := by
  have hr := b.radius_pos n
  have hh := height_pos n
  have hk := zero_lt_one.trans_le b.positive
  have hp := b.width
  have hl : K * height n / (radius m n / 4) ≤ height n / ρ := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_left (b.lip.trans (b.base n)) hh.le]
  unfold ramp
  refine (gate.lip (show 0 < radius m n / 4 by positivity)
    (mul_pos hk hh).le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul hl (depth_lip L _ _) (abs_nonneg _) (by positivity)

def shift (L : ℝ) (n : ℕ) : Shift L where
  val := ramp L m K n
  nonneg x := gate.nonneg (div_pos (b.radius_pos n) (by norm_num))
    (mul_nonneg (zero_le_one.trans b.positive) (height_pos n).le) _
  lip := ⟨_, b.ramp_lip L n⟩
  near := ⟨3 * radius m n / 4, by have := b.radius_pos n; positivity, fun _ => b.ramp_zero n⟩

def drop (L : ℝ) (n : ℕ) : Drop L := ⟨b.shift L n, b.shift L n⟩

def total (L m K : ℝ) (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, ramp L m K j x

theorem total_succ (L m K : ℝ) (n : ℕ) (x : ℝ) :
    total L m K (n + 1) x = total L m K n x + ramp L m K n x :=
  Finset.sum_range_succ _ _

include b in
theorem total_nonneg (L : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ total L m K n x :=
  Finset.sum_nonneg fun j _ => (b.shift L j).nonneg x

include b in
theorem total_lip (L : ℝ) (n : ℕ) (x y : ℝ) :
    |total L m K n x - total L m K n y| ≤ height n / ρ * |x - y| := by
  have hp := b.width
  induction n with
  | zero =>
    simp only [total, Finset.range_zero, Finset.sum_empty, sub_zero, abs_zero]
    exact mul_nonneg (div_nonneg (height_pos _).le hp.le) (abs_nonneg _)
  | succ n ih =>
    rw [total_succ, total_succ, add_sub_add_comm, height_succ, mul_div_assoc]
    have ht := abs_add_le (total L m K n x - total L m K n y)
      (ramp L m K n x - ramp L m K n y)
    linarith only [ht, ih, b.ramp_lip L n x y, abs_nonneg (total L m K n x - total L m K n y)]

theorem run (i : Pair L) (n : ℕ) (x : ℝ) :
    i.val.g x - (Drop.run i (b.drop L) n).val.g x = total L m K n x ∧
      (Drop.run i (b.drop L) n).val.k x - i.val.k x = total L m K n x := by
  induction n with
  | zero => simp [Drop.run, total]
  | succ n ih =>
    rw [Drop.run, Drop.upper_growth, Drop.lower_growth, total_succ]
    change _ - (_ - ramp L m K n x) = _ ∧ _ + ramp L m K n x - _ = _
    constructor <;> linarith only [ih.1, ih.2]

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
