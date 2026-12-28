module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Window
import Mathlib.Tactic.Linarith

/-! Amplification without a scaling exponent for the thermal unit.
The measured bond factor is decreasing. Dividing a lattice length by
k therefore costs at most (k + 1)^3 in dose once the quotient is at
least k. The same inequality applies to a moving dose in the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n k : ℕ} {q : ℝ}

namespace Unit

theorem cost_div (hν : IsFreeBoundaryState betaChi ν) (hk : 0 < k) (hn : k ≤ n / k) :
    T ν n ≤ ((k : ℝ) + 1)^3 * T ν (n / k) := by
  have ha : n ≤ (k + 1) * (n / k) := by
    rw [add_mul, one_mul]
    have := Nat.mod_add_div n k
    have := Nat.mod_lt n hk
    omega
  have hb : (n : ℝ) ≤ ((k : ℝ) + 1) * (↑(n / k : ℕ) : ℝ) := by exact_mod_cast ha
  rw [T, T, ← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) hb 3)
    (p_antitone hν (Nat.div_le_self _ _)) (p_nonneg _ _) (by positivity)

theorem temperature_le_div (hν : IsFreeBoundaryState betaChi ν) (hk : 0 < k)
    (hn : k ≤ n / k) (hq : ((k : ℝ) + 1)^3 ≤ q) :
    temperature betaChi (T ν) n q ≤ temperature betaChi (T ν) (n / k) 1 := by
  have ht := T_pos hν (hk.trans_le hn)
  have hn' := T_pos hν ((hk.trans_le hn).trans_le (Nat.div_le_self _ _))
  apply sub_le_sub_left
  rw [div_le_div_iff₀ ht hn', one_mul]
  exact (cost_div hν hk hn).trans (mul_le_mul_of_nonneg_right hq ht.le)

end Unit

/-- The shorter spin separation is measured at unit dose. The comparison
is pointwise and does not use convergence on any selected sequence. -/
theorem rate_lower_div (hν : IsFreeBoundaryState betaChi ν) (hk : 0 < k)
    (hn : k ≤ n / k) (hq : ((k : ℝ) + 1)^3 ≤ q)
    (hb : 0 < temperature betaChi (Unit.T ν) n q) :
    (k : ℝ) * rate betaChi (Unit.T ν) m (n / k) 1 ≤ rate betaChi (Unit.T ν) m n q := by
  have hle := Unit.temperature_le_div hν hk hn hq
  have ht := Unit.T_pos hν (hk.trans_le hn)
  have hband : temperature betaChi (Unit.T ν) (n / k) 1 ∈ Set.Ioc 0 betaChi :=
    ⟨hb.trans_le hle, sub_le_self _ (by positivity)⟩
  have ha := m_antitoneOn_Ioc (Set.mem_Ioc.mpr ⟨hb, hle.trans hband.2⟩) hband hle
  rw [rate, rate, ← mul_assoc]
  have hc : (k : ℝ) * (↑(n / k : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n k
  exact mul_le_mul hc ha (m_nonneg hband) (Nat.cast_nonneg _)

/-- At every sufficiently large length the same lower estimate holds for
all admissible larger doses. The starting length depends only on k. -/
theorem Positive.uniform_cubic (h : Positive betaChi (Unit.T ν) m)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, ∀ q : ℝ,
      ((k : ℝ) + 1)^3 ≤ q → 0 < temperature betaChi (Unit.T ν) n q →
      (k : ℝ) * c ≤ rate betaChi (Unit.T ν) m n q := by
  obtain ⟨c, hc, hl⟩ := h
  refine ⟨c, hc, fun k hk => ?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop hk.ne').eventually
    ((eventually_ge_atTop k).and hl)] with n hn q hq hb
  exact (mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg k)).trans
    (rate_lower_div hν hk hn.1 hq hb)

variable {ι : Type*} {l : Filter ι} {u : ι → ℕ} {d : ι → ℝ}

/-- Divergence holds as the dose and the lattice length tend to infinity
together. The heated row only has to stay at positive temperature. -/
theorem Positive.diverges (h : Positive betaChi (Unit.T ν) m)
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u l atTop) (hd : Tendsto d l atTop)
    (hb : ∀ᶠ i in l, 0 < temperature betaChi (Unit.T ν) (u i) (d i)) :
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) (d i)) l atTop := by
  obtain ⟨c, hc, hl⟩ := h.uniform_cubic hν
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (x / c))
  obtain ⟨hk, hx⟩ := max_lt_iff.mp hk
  filter_upwards [hu.eventually (hl k (Nat.cast_pos.mp hk)),
    hd.eventually (eventually_ge_atTop ((k + 1 : ℝ)^3)), hb] with i hi hi' hi''
  exact ((div_lt_iff₀ hc).mp hx).le.trans (hi _ hi' hi'')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
