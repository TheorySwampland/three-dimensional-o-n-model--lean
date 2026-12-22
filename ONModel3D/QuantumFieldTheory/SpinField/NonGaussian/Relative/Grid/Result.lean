module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Row

/-! Close the simultaneous first moment estimate on all dyadic
subcells by halving a finite initial bound. The conclusion holds
also for rows of zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
  [∀ t, IsFiniteMeasure (μ t)] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {A : Finset Site} {o : Site} {ρ K Z C : ℝ} {m n j i k : ℕ}

def First (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (F : Clock Ω) (μ : Site → Measure Ω) (A : Finset Site) (Z : ℝ) :=
  ∀ o i, block o i ⊆ A →
    row F μ (block o i) 1 ≤ mass μ (block o i) * (Z * duration ν ρ i)

def Rates (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (F : Clock Ω) (μ : Site → Measure Ω) (A : Finset Site) (m n j : ℕ) (K : ℝ) :=
  ∀ Z : ℝ, 1 ≤ Z → First ν ρ F μ A Z →
    ∀ t ∈ A, Prices ν ρ F (μ t) A (incoming μ) t m n j K Z

omit [∀ t, IsFiniteMeasure (μ t)] in
theorem First.mono (g : First ν ρ F μ A Z) (hν : IsFreeBoundaryState betaChi ν)
    {U : ℝ} (hu : Z ≤ U) : First ν ρ F μ A U :=
  fun b l hb => (g b l hb).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (duration_pos hν ρ l).le) (mass_nonneg μ _))

theorem Rates.improve (g : Rates ν ρ F μ A m n j K)
    (hν : IsFreeBoundaryState betaChi ν) (r : Ratio ν ρ m n j K C)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hZ : 8 * C ≤ Z) (hz : First ν ρ F μ A (2*Z))
    (hA : block o i ⊆ A) (hk : k ≤ m) :
    row F μ (block o i) k ≤
      2 * mass μ (block o i) * (Z/2 * duration ν ρ i)^k := by
  have hc := r.pos
  have hp : 0 < Z := by linarith
  have hd := duration_pos hν ρ i
  have hg := row_bound (o := o) (fun t ht => g (2*Z) (by linarith) hz t (hA ht))
    r (by omega) hn (by positivity) hA
  refine lower (by positivity) hk (hg.trans (mul_le_mul_of_nonneg_left ?_ (mass_nonneg _ _)))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (le_trans ?_
    (pow_le_pow_right₀ (by linarith : 1 ≤ Z/2) hm)) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hZ hp.le]

theorem Rates.first (g : Rates ν ρ F μ A m n j K)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ < 3) (r : Ratio ν ρ m n j K C)
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    First ν ρ F μ A (8*C) := by
  have hc := r.pos
  have hd := duration_pos hν ρ 0
  obtain ⟨d,h⟩ := pow_unbounded_of_one_lt ((A.card:ℝ)/(8*C*duration ν ρ 0))
    (by norm_num : (1:ℝ) < 2)
  have hb : First ν ρ F μ A (8*C*2^d) := by
    intro b l hl
    refine (bounded F μ _).trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (Finset.card_le_card hl)).trans ?_) (mass_nonneg _ _))
    refine ((div_lt_iff₀ (by positivity)).mp h).le.trans ?_
    have hx := duration_mono hν hρ (Nat.zero_le l)
    nlinarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8*C*2^d)]
  clear h
  induction d with
  | zero => simpa only [pow_zero,mul_one] using hb
  | succ d ih =>
    rw [pow_succ',← mul_assoc,mul_right_comm (8*C) 2,mul_comm _ 2] at hb
    apply ih
    intro b l hl
    refine (g.improve hν r hm hn
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) hb hl
      (show 1 ≤ m by omega)).trans_eq ?_
    ring

theorem Rates.moments (g : Rates ν ρ F μ A m n j K)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ < 3) (r : Ratio ν ρ m n j K C)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : block o i ⊆ A) (hk : k ≤ m) :
    row F μ (block o i) k ≤
      2 * mass μ (block o i) * (4*C * duration ν ρ i)^k := by
  have hc := r.pos
  have h := g.first hν hρ r hm hn
  rw [show 4*C = 8*C/2 by ring]
  exact g.improve hν r hm hn le_rfl (h.mono hν (by linarith)) hA hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
