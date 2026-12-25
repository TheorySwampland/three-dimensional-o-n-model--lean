module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Low

/-! The Schatten norms of the second and the third cumulant, corollary 4 of
research/phase-diagram/work/deficit-merge.md, and the two interface statements of module 五 of
research/phase-diagram/work/deficit.md on them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem interpolate_le {p σ q : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ) (hq : 1 ≤ q) :
    ((12 * σ) ^ (p - 2) * (27 * q ^ 3 * σ ^ 2)) ^ (1 / p) ≤ 324 * (σ * q ^ (3 / p)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : (12 * σ) ^ (p - 2) * (27 * q ^ 3 * σ ^ 2) ≤ 27 * q ^ 3 * (12 * σ) ^ p := by
    have e : (12 * σ) ^ p = (12 * σ) ^ (p - 2) * (12 * σ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
    rw [e]
    have h2 : 0 ≤ (12 * σ) ^ (p - 2) * (27 * q ^ 3 * σ ^ 2) := by positivity
    calc _ ≤ 144 * ((12 * σ) ^ (p - 2) * (27 * q ^ 3 * σ ^ 2)) := by linarith
      _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans ?_
  have e1 : (27 * q ^ 3 * (12 * σ) ^ p) ^ (1 / p) = 27 ^ (1 / p) * q ^ (3 / p) * (12 * σ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by positivity : 0 ≤ 12 * σ), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_natCast q 3, ← Real.rpow_mul hq0.le]
    congr 3; push_cast; ring
  have h3 : (27:ℝ) ^ (1 / p) ≤ 27 := by
    calc (27:ℝ) ^ (1 / p) ≤ 27 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [div_le_one hp0]; linarith)
      _ = 27 := Real.rpow_one _
  rw [e1]
  have h4 : 0 ≤ q ^ (3 / p) * (12 * σ) := by positivity
  calc _ = 27 ^ (1 / p) * (q ^ (3 / p) * (12 * σ)) := by ring
    _ ≤ 27 * (q ^ (3 / p) * (12 * σ)) := mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

/-- Both kinds of norms of the second and the third cumulant with one slot in an interval. -/
theorem low_bound (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R → ∀ w u : ℝ, 1 / R ≤ w →
      1 / R ≤ u → ∀ (t : ℤ) (r : ℕ), 2 ≤ r → r ≤ 3 → ∀ (a b : Fin r) (v v' : ℝ), 0 ≤ v →
        v ≤ 29/60 * r → 0 ≤ v' → v' ≤ 1/40000 →
          ((ρ - 3/2) * r + v + v' ≤ -(1/20) →
            Schatten.top (low i j ν R w a b t u) ≤ C * (w ^ v * u ^ v')) ∧
          ∀ p : ℝ, 2 ≤ p → (ρ - 3/2) * r + v + v' + 3 / p ≤ -(1/20) →
            Schatten.norm p (low i j ν R w a b t u) ≤ C * (w ^ v * u ^ v') := by
  obtain ⟨C, hC, hpart⟩ := low_part h hρ0 hρ C₀
  obtain ⟨G, hG, hgeo⟩ := geometric_small
  have hC0 : 0 < C := by linarith
  refine ⟨324 * C * G, by nlinarith, ?_⟩
  intro R hR hrec w u hw hu t r hr2 hr3 a b v v' hv hv1 hv' hv1'
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hq (k : ℕ) : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hwu : 0 < w ^ v * u ^ v' := by positivity
  have hp (k) (hk : k ∈ range (Nat.log 2 R + 1)) := hpart R hR hrec w u hw hu t r hr2 hr3 a b v v' hv
    hv1 hv' hv1' k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [low_eq_sum]
  constructor
  · intro hγ
    refine (top_sum_le _ _).trans ((sum_le_sum fun k hk => (hp k hk).1).trans ?_)
    have h1 := hgeo (Nat.log 2 R + 1) _ hγ
    calc _ = 12 * C * (w ^ v * u ^ v') * ∑ k ∈ range (Nat.log 2 R + 1),
          ((2:ℝ) ^ k) ^ ((ρ - 3/2) * r + v + v') := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [partSize]; ring
      _ ≤ 12 * C * (w ^ v * u ^ v') * G := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 324 * C * (w ^ v * u ^ v') * G := by gcongr; norm_num
      _ = _ := by ring
  · intro p hp2 hγ
    refine (Schatten.norm_sum_le (by linarith) _ _).trans ((sum_le_sum fun k hk =>
      (norm_interpolate hp2 _ (hp k hk).1 (hp k hk).2).trans (interpolate_le hp2 (by
        unfold partSize; positivity) (hq k))).trans ?_)
    have h1 := hgeo (Nat.log 2 R + 1) _ hγ
    calc _ = 324 * C * (w ^ v * u ^ v') * ∑ k ∈ range (Nat.log 2 R + 1),
          ((2:ℝ) ^ k) ^ ((ρ - 3/2) * r + v + v' + 3 / p) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [partSize, Real.rpow_add (by positivity) _ (3 / p)]; ring
      _ ≤ 324 * C * (w ^ v * u ^ v') * G := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

/-- Without an interval. -/
theorem low_full {R : ℕ} {w : ℝ} (hw : w ≤ 1) {r : ℕ} (a b : Fin r) : low i j ν R w a b 0 1 =
    unfold a fun x => |zero i j ν R (slab 1 w R) x| := by
  rw [low]
  congr 1
  funext x
  rw [Tensor.restrict]
  refine ite_eq_left ?_
  have h := (mem_slab (x b).2).2
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Int.cast_zero, zero_add]
  exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg R)

/-- The second and the third cumulant in a thin layer. -/
theorem cumulant_low (h : Setting β ν i j) : CumulantLow i j ν := by
  refine ⟨1/40000, by norm_num, 1/10^4, by norm_num, fun η hη hη1 C₀ => ?_⟩
  have hη2 : η ≤ 1/10000 := hη1.trans (by norm_num)
  obtain ⟨C, hC, hlow⟩ := low_bound h (ρ := 1 + η) (by linarith) (by linarith) C₀
  refine ⟨C, hC, 1, fun R hR hrec w hw hw1 r hr a b => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one hR0]; exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hr2 : 2 ≤ r := by omega
  have hr3 : r ≤ 3 := by omega
  have hr2' : (2:ℝ) ≤ r := by exact_mod_cast hr2
  have hr3' : (r:ℝ) ≤ 3 := by exact_mod_cast hr3
  have hηr : η * r ≤ 3/10000 := by nlinarith
  constructor
  · have h1 := (hlow R hR hrec w 1 hw hR1 0 r hr2 hr3 a b (((r:ℝ) - 1) / 2 + 1/10) 0 (by linarith)
      (by linarith) le_rfl (by norm_num)).1 (by linarith)
    rw [low_full hw1, Real.one_rpow, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num)
  · intro t u hu hu1
    exact (hlow R hR hrec w u hw hu t r hr2 hr3 a b (1/40000) (1/40000) (by norm_num) (by linarith)
      (by norm_num) le_rfl).2 4 (by norm_num) (by linarith)

/-- The second and the third cumulant in the full box. -/
theorem cumulant_full (h : Setting β ν i j) : CumulantBox i j ν := by
  refine ⟨1/10^4, by norm_num, fun η hη hη1 C₀ => ?_⟩
  have hη2 : η ≤ 1/10000 := hη1.trans (by norm_num)
  obtain ⟨C, hC, hlow⟩ := low_bound h (ρ := 1 + η) (by linarith) (by linarith) C₀
  refine ⟨C, 1, fun R hR hrec r hr a => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one hR0]; exact_mod_cast hR
  have hr2 : 2 ≤ r := by omega
  have hr3 : r ≤ 3 := by omega
  have hr2' : (2:ℝ) ≤ r := by exact_mod_cast hr2
  have hr3' : (r:ℝ) ≤ 3 := by exact_mod_cast hr3
  have hηr : η * r ≤ 3/10000 := by nlinarith
  have h1 := (hlow R hR hrec 1 1 hR1 hR1 0 r hr2 hr3 a a 0 0 le_rfl (by linarith) le_rfl
    (by norm_num)).2 (13/4) (by norm_num) (by linarith)
  rw [low_full le_rfl, Real.one_rpow, one_mul, mul_one] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
