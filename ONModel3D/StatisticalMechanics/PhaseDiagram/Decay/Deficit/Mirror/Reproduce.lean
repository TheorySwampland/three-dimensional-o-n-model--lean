module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Avoid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Tower

/-! Reproducing the zero shift from a bounded set of translations transverse to every lattice
face, deficit-mirror.md, L5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open Cumulant.Model (IsFace mem_box)
open Table.Smooth (coefficient)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Source (Cancels moved)

/-- A single integral ray transverse to the axes and the six face diagonals. -/
def ray : Site := ![1,2,4]

theorem ray_bound (c : Fin 3) : |ray c| ≤ 4 := by
  fin_cases c <;> norm_num [ray]

theorem ray_ne {n : Normal} (hn : IsFace n) : n.ht ray ≠ 0 := by
  rcases hn with ⟨k, rfl⟩ | ⟨k, i, h, s, hs, rfl⟩
  · change 2 * ray k ≠ 0
    fin_cases k <;> norm_num [ray]
  · change ray k + s * ray i ≠ 0
    rcases hs with rfl | rfl <;> fin_cases k <;> fin_cases i <;>
      first | exact (h (by rfl)).elim | norm_num [ray]

/-- All nodes of one extrapolation fit in this cube. -/
theorem node_mem {q K j : ℕ} (hj : j ∈ range K) :
    step q j • ray ∈ Table.Smooth.box (4 * q * K^2) := by
  obtain ⟨ha, hb⟩ := step_bounds q (mem_range.1 hj)
  refine mem_box.2 fun c => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ step q j)]
  refine (mul_le_mul hb (ray_bound c) (abs_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem reproduce_pow {q K e : ℕ} (hq : 0 < q) (he : e < K) :
    ∑ i ∈ range K, coefficient q K i * (step q i : ℝ)^e = (0:ℝ)^e := by
  have h := Table.Smooth.extrapolate hq K (Polynomial.X ^ e)
    ((Polynomial.degree_X_pow_le _).trans_lt (by exact_mod_cast he))
  simpa only [step_cast, Polynomial.eval_pow, Polynomial.eval_X] using h.symm

theorem coefficient_mass {q : ℕ} (hq : 0 < q) (K : ℕ) :
    ∑ i ∈ range K, |coefficient q K i| ≤ 2 * (K:ℝ) := by
  refine (sum_le_card_nsmul _ _ 2 fun i hi => Table.Smooth.coefficient_le hq (mem_range.1 hi)).trans_eq ?_
  rw [card_range, nsmul_eq_mul, mul_comm]

/-- The defect of the extrapolation, as a signed sum over an integer cube. -/
def remainder (q K : ℕ) : Site → ℝ :=
  lineWeight (range K) (step q) (fun i => -coefficient q K i) 1 ray

theorem remainder_cancels {q : ℕ} (hq : 0 < q) (K : ℕ) :
    Cancels (4 * q * K^2) K (1 + 2 * (K:ℝ)) (remainder q K) := by
  refine line_cancel (fun _ hi => node_mem hi) ?_ fun e he => ?_
  · simpa using add_le_add le_rfl (coefficient_mass hq K) (a := 1)
  · simp only [one_mul, neg_mul, sum_neg_distrib, reproduce_pow hq he, add_neg_cancel]

theorem moved_remainder {N : ℕ+} (q K : ℕ) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    moved (4 * q * K^2) (remainder q K) F σ =
      F σ - ∑ i ∈ range K, coefficient q K i * F (Cumulant.Model.move (step q i • ray) σ) := by
  rw [remainder, moved_line (fun _ hi => node_mem hi)]
  simp only [one_mul, neg_mul, sum_neg_distrib, sub_eq_add_neg]

/-- A common set of translations separates every prescribed pair along its chosen direction. -/
theorem exists_nodes {ι : Type*} (B : Finset ι) (n : ι → Normal) (x y : ι → Site)
    (hn : ∀ i ∈ B, IsFace (n i)) {v : ℕ} (hv : 0 < v) (K : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 * v * (#B * K + 1) ∧ ∀ i ∈ B, ∀ j ∈ range K,
      (v:ℤ) ≤ |(n i).ht (y i + step q j • ray) - (n i).ht (x i)| := by
  obtain ⟨q, hq, hq', h⟩ := exists_spacing B (fun i => (n i).ht (y i) - (n i).ht (x i))
    (fun i => (n i).ht ray) (fun i hi => ray_ne (hn i hi)) hv K
  refine ⟨q, hq, hq', fun i hi j hj => ?_⟩
  rw [map_add, map_zsmul, smul_eq_mul, add_sub_right_comm, mul_comm]
  exact h i hi j hj

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
