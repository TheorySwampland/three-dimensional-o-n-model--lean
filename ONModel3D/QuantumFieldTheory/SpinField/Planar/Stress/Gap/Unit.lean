module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Linear

/-!
# Unit prediction tests for the XY spin-two gap

Both radii and the bounded local observable may vary independently from
test to test. Passing to an arbitrary prediction bound uses only right
continuity in that bound, so the argument includes a zero envelope.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ ε C e : ℝ} {c : Part}

/-- A unit-envelope local observable with one radius in the doubling interval. -/
structure Sample (c : Part) (ε : ℝ) where
  r : ℕ
  n : ℕ
  k : ℕ
  X : Observable
  pos : 0 < r
  start : r ≤ n
  lower : n ≤ k
  upper : k ≤ 2 * n
  admissible : Admissible c X
  support : DependsOn X (box r : Set Site)
  envelope : PredictionBound ε r n X 1

namespace Sample

variable (q : Sample c ε)

theorem n_pos : 0 < q.n := q.pos.trans_le q.start

theorem k_pos : 0 < q.k := q.n_pos.trans_le q.lower

/-- The physical radius of the support. -/
def size : ℝ := (q.r : ℝ) / q.n

/-- The ratio of the observation radius to the normalization radius. -/
def ratio : ℝ := (q.k : ℝ) / q.n

theorem ratio_mem : q.ratio ∈ Set.Icc (1 : ℝ) 2 := by
  have hn : 0 < (q.n : ℝ) := by exact_mod_cast q.n_pos
  exact ⟨(one_le_div hn).mpr (by exact_mod_cast q.lower),
    (div_le_iff₀ hn).mpr (by exact_mod_cast q.upper)⟩

/-- A simultaneous test of both finite-scale estimates and the meter bound. -/
def Pass (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ C e M : ℝ) : Prop :=
  |antipodal ν Δ c q.X q.n| ≤ M ∧
  |antipodal ν Δ c q.X q.k - antipodal ν Δ c q.X q.n| ≤ e ∧
  (q.k : ℝ) ^ 3 * prediction q.X q.k ≤ C * |antipodal ν Δ c q.X q.n| + e

end Sample

/-- The same size cutoff works for the comparison and the meter. -/
def UnitComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ)
    (c : Part) (ε C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℕ, 0 < K ∧
    ∀ q : Sample c ε, K * q.r ≤ q.n → q.Pass ν Δ C e K

theorem antipodal_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ)
    {X : Observable} (hX : Admissible c X) (a : ℝ) (k : ℕ) :
    antipodal ν Δ c (a • X) k = a * antipodal ν Δ c X k := by
  have h := IsBoundedObservable.of_admissible hX
  simpa only [zero_smul, add_zero, zero_mul] using antipodal_linear ν Δ c h h a 0 k

theorem support_smul {r : ℕ} {X : Observable}
    (h : DependsOn X (box r : Set Site)) (a : ℝ) :
    DependsOn (a • X) (box r : Set Site) := by
  intro σ τ hστ
  simp only [Pi.smul_apply, h hστ]

private theorem pass_pos {K r n k : ℕ} {X : Observable}
    (hK : 0 < K) (hq : ∀ q : Sample c ε, K * q.r ≤ q.n → q.Pass ν Δ C e K)
    (hr : 0 < r) (hn : K * r ≤ n)
    (hX : Admissible c X) (hs : DependsOn X (box r : Set Site))
    (hk : n ≤ k) (hk' : k ≤ 2 * n)
    {M : ℝ} (hM : 0 < M) (he : PredictionBound ε r n X M) :
    |antipodal ν Δ c X n| ≤ K * M ∧
    |antipodal ν Δ c X k - antipodal ν Δ c X n| ≤ e * M ∧
    (k : ℝ) ^ 3 * prediction X k ≤ C * |antipodal ν Δ c X n| + e * M := by
  have hu : PredictionBound ε r n (M⁻¹ • X) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hM), inv_mul_cancel₀ hM.ne'] using he.smul M⁻¹
  let q : Sample c ε :=
    ⟨r, n, k, M⁻¹ • X, hr, (Nat.le_mul_of_pos_left _ hK).trans hn, hk, hk',
      hX.smul _, support_smul hs _, hu⟩
  have h := hq q hn
  simp only [Sample.Pass, q, antipodal_smul ν Δ hX, prediction_smul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hM)] at h
  refine ⟨(inv_mul_le_iff₀ hM).mp h.1 |>.trans_eq (mul_comm ..),
    (inv_mul_le_iff₀ hM).mp h.2.1 |>.trans_eq (mul_comm ..), ?_⟩
  have hw := mul_le_mul_of_nonneg_left h.2.2 hM.le
  rwa [mul_left_comm M _ (M⁻¹ * prediction X k), mul_inv_cancel_left₀ hM.ne',
    mul_add, mul_left_comm M C, mul_inv_cancel_left₀ hM.ne', mul_comm M e] at hw

private theorem pass {K r n k : ℕ} {X : Observable}
    (hK : 0 < K) (hq : ∀ q : Sample c ε, K * q.r ≤ q.n → q.Pass ν Δ C e K)
    (hr : 0 < r) (hn : K * r ≤ n)
    (hX : Admissible c X) (hs : DependsOn X (box r : Set Site))
    (hk : n ≤ k) (hk' : k ≤ 2 * n)
    {M : ℝ} (he : PredictionBound ε r n X M) :
    |antipodal ν Δ c X n| ≤ K * M ∧
    |antipodal ν Δ c X k - antipodal ν Δ c X n| ≤ e * M ∧
    (k : ℝ) ^ 3 * prediction X k ≤ C * |antipodal ν Δ c X n| + e * M := by
  have hM : Tendsto (fun t : ℝ => t) (𝓝[>] M) (𝓝 M) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ t : ℝ in 𝓝[>] M,
      |antipodal ν Δ c X n| ≤ K * t ∧
      |antipodal ν Δ c X k - antipodal ν Δ c X n| ≤ e * t ∧
      (k : ℝ) ^ 3 * prediction X k ≤ C * |antipodal ν Δ c X n| + e * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmt : M < t := ht
    exact pass_pos hK hq hr hn hX hs hk hk' (he.nonneg.trans_lt hmt) (he.mono hmt.le)
  exact ⟨ge_of_tendsto (hM.const_mul _) (h.mono fun _ h' => h'.1),
    ge_of_tendsto (hM.const_mul _) (h.mono fun _ h' => h'.2.1),
    ge_of_tendsto ((hM.const_mul _).const_add _) (h.mono fun _ h' => h'.2.2)⟩

theorem UnitComparison.finite (h : UnitComparison ν Δ c ε C) :
    FiniteComparison ν Δ c ε C := by
  intro e he
  obtain ⟨K, hK, hq⟩ := h e he
  exact ⟨K, hK, fun _ hr _ hn _ hX hs _ hM _ hk hk' =>
    (pass hK hq hr hn hX hs hk hk' hM).2⟩

theorem UnitComparison.meter (h : UnitComparison ν Δ c ε C) : MeterBound ν Δ c ε := by
  obtain ⟨K, hK, hq⟩ := h 1 one_pos
  exact ⟨K, Nat.cast_pos.mpr hK, K, fun _ hr n hn _ hX hs _ hM =>
    (pass hK hq hr hn hX hs le_rfl (by omega : n ≤ 2 * n) hM).1⟩

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
