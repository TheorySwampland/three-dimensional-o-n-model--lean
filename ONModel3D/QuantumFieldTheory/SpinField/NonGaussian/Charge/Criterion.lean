module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log

/-! The finite scale charge criterion from the separated dipole estimates
and the second moment of encounters. In the Wick case, the criterion
bounds the growth of the second harmonic at every dyadic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Filter MeasureTheory Critical
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {ε C : ℝ}

/-- One fixed and one averaged ordinary leg at a separated double insertion. -/
def FixedLegBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ M : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 0 < R → ∀ x ∈ box R, ∀ y ∈ box R,
    (R : ℝ) ≤ M * dist x y →
    Dipole.fixedAverage ν R x y ≤ A * Real.sqrt (Dipole.magnetic ν R) *
      Real.sqrt (Dipole.harmonic ν R)

/-- The two internal distances in opposite cubes are allowed to differ. -/
def AcrossBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {m R : ℕ} {D E : Finset Site},
    Separated ν m R D E → Tail.Across ν D E A

/-- Only the second moment estimate at regular radii is needed. -/
def EncounterBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, Regular (mass ν) ε C R →
    (overlap ν R / mass ν R)^2 ≤ B * gap ν R

private theorem positive_gap {A B K m : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hm : 0 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ d t w : ℝ,
      1 / 128 ≤ A * (d + Real.sqrt t + w) → t ^ 2 ≤ B*d →
      (∀ k : ℝ, 0 < k → w ≤ k^2 * (m * Real.sqrt t) + K/k) → c ≤ d := by
  let k := 256*A*K
  have hk : 0 < k := by unfold k; positivity
  let f (x : ℝ) := A * (x + Real.sqrt (Real.sqrt (B*x)) +
    (k^2 * (m * Real.sqrt (Real.sqrt (B*x))) + K/k))
  have hc : Continuous f := by unfold f; fun_prop
  have hzero : f 0 < 1/128 := by
    have ht : A * (K/k) = 1/256 := by unfold k; field_simp
    simp only [f,mul_zero,Real.sqrt_zero,zero_add,ht]
    norm_num
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 1/128 :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds hzero)
  obtain ⟨c,hc₀,hc'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hsmall).exists
  refine ⟨c,hc₀,fun d t w hl ht hw => ?_⟩
  by_contra! h
  have hs : Real.sqrt t ≤ Real.sqrt (Real.sqrt (B*c)) :=
    Real.sqrt_le_sqrt ((le_abs_self t).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (ht.trans (mul_le_mul_of_nonneg_left h.le hB.le))))
  have hup : A * (d + Real.sqrt t + w) ≤ f c := by
    unfold f
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h.le hs)
      ((hw k hk).trans (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs hm) (sq_nonneg _)) le_rfl))) hA.le
  exact hc'.not_ge (hl.trans hup)

theorem regular_gap (hν : IsFreeBoundaryState β ν) (he : 0 < ε)
    (hc : 1 ≤ C) (hf : FixedLegBound ν) (hx : AcrossBound ν)
    (ho : EncounterBound ν ε C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, Regular (mass ν) ε C R → c ≤ gap ν R := by
  obtain ⟨M,hM,hs⟩ := exists_separated hν he hc
  obtain ⟨A,hA,hl⟩ := covariance_lower hν M (hf M)
  obtain ⟨K,hK,hu⟩ := covariance_upper hν he hc M hx
  obtain ⟨B,hB,hb⟩ := ho
  obtain ⟨c,hc',ht⟩ := positive_gap hA hB hK (show 0 ≤ Real.sqrt M / 2 by positivity)
  refine ⟨c,hc',?_⟩
  filter_upwards [eventually_ge_atTop M,hb] with R hr h
  intro hR
  obtain ⟨D,E,hsep⟩ := hs R hr hR
  exact ht _ _ _ (hl (hM.trans_le hr) hsep) (h hR) (hu hR hsep)

/-- A dyadic record of the mass is a regular radius with constant 2^ε. -/
theorem regular_of_record (hν : IsFreeBoundaryState β ν) (he : 0 ≤ ε) {n : ℕ}
    (hn : Budget.IsRecord (Budget.dyadicLog (mass ν)) ε n) :
    Regular (mass ν) ε ((2:ℝ)^ε) (2^n) := by
  intro r h1 h2
  rw [Nat.cast_pow,Nat.cast_two]
  exact (div_le_iff₀ (mass_pos hν _)).mp
    (hn.ratio_le (mass_pos hν) (mass_mono hν) he h1 h2)

/-- Arbitrarily late records force the exact integer-radius regularity
condition. The power comparison is local to the chosen outer radius. -/
theorem dyadic_mass_bound (hν : IsFreeBoundaryState β ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (he : 0 < ε)
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop,
      Regular (mass ν) ε ((2:ℝ)^ε) R → c ≤ gap ν R) :
    ∃ K : ℝ, ∀ n : ℕ, Real.logb 2 (mass ν (2^n)) ≤ ε * n + K := by
  by_contra! hn
  have hr : ∃ᶠ n in atTop, Budget.IsRecord (Budget.dyadicLog (mass ν)) ε n := by
    apply Budget.frequently_record
    intro K
    obtain ⟨n,hn⟩ := hn K
    exact ⟨n,by unfold Budget.dyadicLog; linarith only [hn]⟩
  obtain ⟨c,hc,hg⟩ := hb
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
    (by decide)
  have hp := (gap_tendsto hν hF hW).eventually (gt_mem_nhds hc)
  obtain ⟨n,hn,h₁,h₂⟩ := (hr.and_eventually (ht.eventually (hg.and hp))).exists
  exact h₂.not_ge (h₁ (regular_of_record hν he.le hn))

/-- The three finite-scale estimates force subpower growth in the
diagonal Wick case. No fixed lower growth exponent for the charge mass
is part of the conclusion or its assumptions. -/
theorem subpower (hν : IsFreeBoundaryState β ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hf : FixedLegBound ν) (hx : AcrossBound ν)
    (ho : ∀ p : ℝ, 0 < p → EncounterBound ν p ((2:ℝ)^p)) :
    ∀ p : ℝ, 0 < p → ∃ K : ℝ, ∀ n : ℕ, Real.logb 2 (mass ν (2^n)) ≤ p * n + K :=
  fun p hp => dyadic_mass_bound hν hF hW hp
    (regular_gap hν hp (Real.one_le_rpow (by norm_num) hp.le) hf hx (ho p hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
