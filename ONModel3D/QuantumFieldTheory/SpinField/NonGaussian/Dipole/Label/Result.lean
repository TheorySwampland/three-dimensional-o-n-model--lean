module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Bound

/-! Scale conversion and the full separated insertion estimate. The
constant is uniform in the diameter, and the fixed ordinary ends of
one sign need not be distinct. At radius zero use the single-site
term of each susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {l s L : ℕ}

theorem Admissible.mono {X Y : List Site} {P N : List Slot} (h : Admissible l X Y P N)
    (hs : s ≤ l) : Admissible s X Y P N where
  balance := h.balance
  layout := {
    spread := h.layout.spread.imp fun h => h.mono hs
    pos := fun x hx a ha => (h.layout.pos x hx a ha).mono hs
    neg := fun x hx b hb => (h.layout.neg x hx b hb).mono hs
    ordinary := h.layout.ordinary.mono hs }

private theorem zero_cost (hν : IsFreeBoundaryState β ν) (m n : ℕ) :
    1 ≤ cost ν 0 m n := by
  have hb : 1 ≤ harmonic ν 0 := by
    simpa only [harmonic,Pressure.box_card,Nat.mul_zero,Nat.zero_add,one_pow,Nat.cast_one,div_one]
      using Charge.one_le_mass hν 0
  have ha : 1 ≤ magnetic ν 0 := by
    simpa only [magnetic,Pressure.box_card,Nat.mul_zero,Nat.zero_add,one_pow,Nat.cast_one,div_one]
      using Threshold.one_le_boxSum hν 0
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_sqrt.mpr hb))
    (one_le_pow₀ (Real.one_le_sqrt.mpr ha))

private theorem small_cube (hL : 0 < L) (l : ℕ) :
    (box l).card ≤ (2*L)^3 * (box (l/L)).card := by
  rw [Pressure.box_card,Pressure.box_card,← mul_pow]
  have ht := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (l/L))
  apply Nat.pow_le_pow_left
  nlinarith only [ht,Nat.zero_le (l/L * L)]

private theorem scale_cost (hν : IsFreeBoundaryState β ν) (hL : 0 < L) (l m n : ℕ) :
    cost ν (l/L) m n ≤ Real.sqrt (((2*L)^3 : ℕ):ℝ) ^ (m+n) * cost ν l m n := by
  let B : ℝ := ((2*L)^3 : ℕ)
  have hb : 0 ≤ B := by unfold B; positivity
  have hp : (box l).card ≤ B * ((box (l/L)).card : ℝ) := by
    unfold B
    exact_mod_cast small_cube hL l
  have hh : harmonic ν (l/L) ≤ B * harmonic ν l :=
    Charge.mean_le_of_card hν (Nat.div_le_self _ _) (small_cube hL l)
  have ha : magnetic ν (l/L) ≤ B * magnetic ν l := by
    rw [magnetic,magnetic,← mul_div_assoc,div_le_div_iff₀ (volume_pos _) (volume_pos _)]
    exact (mul_le_mul (Threshold.boxSum_mono hν (Nat.div_le_self l L)) hp
      (by positivity) (Threshold.boxSum_pos hν l).le).trans_eq (by ring)
  have hu := Real.sqrt_le_sqrt hh
  have hv := Real.sqrt_le_sqrt ha
  rw [Real.sqrt_mul hb] at hu hv
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu m)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv n) (by positivity) (by positivity)).trans_eq ?_
  unfold B cost
  rw [pow_add, mul_pow, mul_pow]
  ring

theorem separated (hν : IsFreeBoundaryState β ν) (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (X Y P N : List Site),
      X.length+Y.length = m → P.length+N.length = n →
      Admissible l X Y (P.map Slot.fixed) (N.map Slot.fixed) →
      corr ν (doubles X Y * labels P / labels N) ≤ C * cost ν l m n := by
  obtain ⟨L,hL,h⟩ := uniform hν m
  obtain ⟨K,hK,hk⟩ := h n
  have hl : 0 < L := by omega
  let B := Real.sqrt (((2*L)^3 : ℕ):ℝ) ^ (m+n)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨max 1 K * B, by positivity, fun l X Y P N hm hn hv => ?_⟩
  have hu : value ν (l/L) X Y (P.map Slot.fixed) (N.map Slot.fixed) ≤
      max 1 K * cost ν (l/L) m n := by
    rcases Nat.eq_zero_or_pos (l/L) with hs | hs
    · rw [hs]
      exact (value_le_one _ _ _ _ _ _).trans (one_le_mul_of_one_le_of_one_le
        (le_max_left _ _) (zero_cost hν m n))
    have hq := (hk _ hs X Y _ _ hm.le (by simpa only [List.length_map] using hn.le)
      (hv.mono (Nat.mul_div_le l L))).mono (le_max_right 1 K)
    simpa only [Bound,hm,List.length_map,hn] using hq
  rw [value, reading_fixed] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (scale_cost hν hl l m n) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
