module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Local

/-!
# The uniform finite comparison from a single spin-two channel

The two scaled antipodal readings use the same coefficient. The vanishing
of the remaining insertion in the reflection quotient controls the wall
prediction, and the doubling interval costs a factor of at most eight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Shell Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ ε p A : ℝ} {c : Part}
    {n : ℕ → ℕ}

/-- Evaluate a physical insertion at the chosen radius, retaining the ratio
of the two volumes implicit in the antipodal measurement. -/
def Local.read (Z : Local c n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ : ℝ) (k : ℕ → ℕ) (j : ℕ) : ℝ :=
  antipodal ν Δ c (Z.X j) (k j) / (n j : ℝ) ^ 3

theorem Shrinks.read_insertion {q : ℕ → Sample c ε} (h : Shrinks q)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    h.insertion.read ν Δ k j = antipodal ν Δ c (q j).X (k j) := by
  have hn : 0 < ((q j).n : ℝ) := by exact_mod_cast (q j).n_pos
  simp only [Local.read, insertion, Sample.insertion, antipodal_smul ν Δ (q j).admissible,
    mul_div_cancel_left₀ _ (pow_pos hn 3).ne']

/-- A common signed coefficient for the two readings, with the remaining
insertion satisfying the test condition `P`. -/
def Recognition (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (p A : ℝ) (P : ∀ n : ℕ → ℕ, Local c n → Prop) : Prop :=
  ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
    ∀ k : ℕ → ℕ, (∀ j, n j ≤ k j) → (∀ j, k j ≤ 2 * n j) →
    ∀ t ∈ Set.Icc (1 : ℝ) 2, Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t) →
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (L : ℝ) (Y : Local c (n ∘ φ)),
        Tendsto (Z.read ν Δ n ∘ φ) atTop (𝓝 L) ∧ Tendsto (Z.read ν Δ k ∘ φ) atTop (𝓝 L) ∧
        Y.Degree 3 ∧ (∀ᶠ j in atTop, prediction (Y.X j) (n (φ j)) ≤ A) ∧
        P (n ∘ φ) ((Z.along hφ.tendsto_atTop).perturb L Y)

/-- Subsequence form of the order gap. The witness `Y` represents the
standard stress, so `Z + L Y` has zero reflection norm. -/
def Channel (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (p A : ℝ) : Prop :=
  Recognition ν Δ c p A (fun _ Z => Z.Vanishes ν)

theorem Sample.wall_le (q : Sample c ε) :
    (q.k : ℝ) ^ 3 * prediction q.X q.k ≤ 8 * prediction q.insertion q.k := by
  have hk : (q.k : ℝ) ≤ 2 * q.n := by exact_mod_cast q.upper
  rw [q.insertion_prediction, ← mul_assoc]
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg q.k) hk 3
  rw [mul_pow] at hp
  norm_num at hp
  exact mul_le_mul_of_nonneg_right hp (prediction_nonneg q.X q.k)

variable {P : ∀ n : ℕ → ℕ, Local c n → Prop}

theorem Recognition.cluster (h : Recognition ν Δ c p A P) (hε : 3 + ε ≤ p)
    (hp : 3 ≤ p) (hd : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n,
      Z.Degree p → P n Z → Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0))
    (hc : PredictionComparison (Admissible c)) :
    ∃ C, ClusterBound ν Δ c ε C := by
  obtain ⟨D, hD, hcomp⟩ := hc
  refine ⟨8 * D * A, ?_⟩
  intro q hq t ht hv
  let n := fun j => (q j).n
  let k := fun j => (q j).k
  have hz := hq.degree.mono hε
  obtain ⟨φ, hφ, L, Y, hn, hk, hy, ha, hzero⟩ :=
    h n hq.grows hq.insertion hz k (fun j => (q j).lower) (fun j => (q j).upper) t ht hv
  refine ⟨φ, L, hφ, hn.congr fun j => hq.read_insertion ν Δ n (φ j),
    hk.congr fun j => hq.read_insertion ν Δ k (φ j), ?_⟩
  intro d he
  have hg := hq.grows.comp hφ.tendsto_atTop
  have hw := Local.prediction_le_of_zero
    (hd _ hg _ ((hz.along hφ.tendsto_atTop).perturb (hy.mono hp) L) hzero) ha
    (div_pos he (show 0 < 8 * D by positivity))
  filter_upwards [hg.eventually hcomp, hw] with j hj hwj
  let u := q (φ j)
  have hi : prediction u.insertion u.k ≤ D * prediction u.insertion u.n :=
    hj u.insertion (u.admissible.smul _) (dependsOn_box_mono u.start
      (support_smul u.support _)) u.k u.lower
  calc
    _ ≤ 8 * prediction u.insertion u.k := u.wall_le
    _ ≤ 8 * (D * (A * |L| + d / (8 * D))) :=
      mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hwj hD.le)) (by norm_num)
    _ = _ := by field_simp

theorem Recognition.comparison (h : Recognition ν Δ c p A P) (hε : 3 + ε ≤ p)
    (hp : 3 ≤ p) (hd : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n,
      Z.Degree p → P n Z → Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0))
    (hc : PredictionComparison IsBoundedObservable) :
    (∃ C, FiniteComparison ν Δ c ε C) ∧ MeterBound ν Δ c ε := by
  obtain ⟨D, hD, hcomp⟩ := hc
  have hc' : PredictionComparison (Admissible c) := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [hcomp] with r hr X hx
    exact hr X (.of_admissible hx)
  obtain ⟨C, hC⟩ := h.cluster hε hp hd hc'
  exact ⟨⟨_, hC.finite⟩, hC.meter⟩

theorem Channel.cluster (h : Channel ν Δ c p A) (hε : 3 + ε ≤ p)
    (hp : 3 ≤ p) (hd : Detects ν) (hc : PredictionComparison (Admissible c)) :
    ∃ C, ClusterBound ν Δ c ε C :=
  Recognition.cluster h hε hp (fun _ hn _ hz hv =>
    Local.Vanishes.prediction_zero hv hd hn hz) hc

theorem Channel.comparison (h : Channel ν Δ c p A) (hε : 3 + ε ≤ p)
    (hp : 3 ≤ p) (hd : Detects ν) (hc : PredictionComparison IsBoundedObservable) :
    (∃ C, FiniteComparison ν Δ c ε C) ∧ MeterBound ν Δ c ε :=
  Recognition.comparison h hε hp (fun _ hn _ hz hv =>
    Local.Vanishes.prediction_zero hv hd hn hz) hc

end Gap

theorem FiniteComparison.mono_const {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {c : Part} {Δ ε C D : ℝ} (h : FiniteComparison ν Δ c ε C) (hle : C ≤ D) :
    FiniteComparison ν Δ c ε D := by
  intro e he
  obtain ⟨K, hK, hu⟩ := h e he
  refine ⟨K, hK, fun r hr n hn X hX hs M hM k hk hk' => ?_⟩
  obtain ⟨ha, hb⟩ := hu r hr n hn X hX hs M hM k hk hk'
  exact ⟨ha, hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) _)⟩

/-- A common finite-comparison constant is available even if the
representatives and the upper bounds were chosen separately by type. -/
theorem comparison_of_channel {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ ε : ℝ}
    (hε : 0 ≤ ε) (hd : Shell.Detects ν)
    (hc : Construction.PredictionComparison IsBoundedObservable)
    (hg : ∀ c, ∃ p A : ℝ, 3 + ε ≤ p ∧ Gap.Channel ν Δ c p A) :
    (∃ C : ℝ, ∀ c, FiniteComparison ν Δ c ε C) ∧ ∀ c, MeterBound ν Δ c ε := by
  have hh (c : Part) : (∃ C, FiniteComparison ν Δ c ε C) ∧ MeterBound ν Δ c ε := by
    obtain ⟨p, A, hp, h⟩ := hg c
    exact h.comparison hp (le_trans (le_add_of_nonneg_right hε) hp) hd hc
  obtain ⟨D, hD⟩ := (hh .diagonal).1
  obtain ⟨F, hF⟩ := (hh .shear).1
  refine ⟨⟨max D F, ?_⟩, fun c => (hh c).2⟩
  intro c
  cases c with
  | diagonal => exact hD.mono_const (le_max_left _ _)
  | shear => exact hF.mono_const (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
