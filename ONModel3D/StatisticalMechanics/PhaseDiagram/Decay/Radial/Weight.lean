module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Two-sided geometric averages of bounded sequences, arrival/radial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

variable {ρ C : ℝ} {f g : ℕ → ℝ}

/-- The smoothed value `∑ i, ρ ^ |i-j| * f i`. -/
def average (ρ : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ := ∑' i, ρ ^ Nat.dist i j * f i

/-- The geometric mean of a delayed amplitude and an energy, `T i`. -/
def transfer (l : ℕ) (a e : ℕ → ℝ) : ℕ → ℝ :=
  average (1/2) fun h => Real.sqrt (a (h-l) * e h)

theorem summable_near (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    Summable fun i => ρ ^ Nat.dist i j := by
  rw [← summable_nat_add_iff j]
  refine (summable_geometric_of_lt_one h0 h1).congr fun i => ?_
  congr 1
  simp only [Nat.dist]
  omega

theorem summable_average (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (j : ℕ) :
    Summable fun i => ρ ^ Nat.dist i j * f i := by
  refine Summable.of_norm_bounded ((summable_near h0 h1 j).mul_right C) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_left (hf i) (pow_nonneg h0 _)

theorem average_nonneg (h0 : 0 ≤ ρ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) : 0 ≤ average ρ f j :=
  tsum_nonneg fun i => mul_nonneg (pow_nonneg h0 _) (hf i)

theorem average_mono (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (hg : ∀ i, |g i| ≤ C)
    (hfg : ∀ i, f i ≤ g i) (j : ℕ) : average ρ f j ≤ average ρ g j :=
  (summable_average h0 h1 hf j).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (hfg i) (pow_nonneg h0 _)) (summable_average h0 h1 hg j)

theorem le_average (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i) (hC : ∀ i, |f i| ≤ C)
    (i j : ℕ) : ρ ^ Nat.dist i j * f i ≤ average ρ f j :=
  (summable_average h0 h1 hC j).le_tsum i fun k _ => mul_nonneg (pow_nonneg h0 _) (hf k)

theorem average_bound (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (j : ℕ) :
    |average ρ f j| ≤ (∑' i, ρ ^ Nat.dist i j) * C := by
  rw [← tsum_mul_right]
  have hs := (summable_average h0 h1 hf j).abs
  have hn : Summable fun i => ‖ρ ^ Nat.dist i j * f i‖ := by
    simpa only [Real.norm_eq_abs] using hs
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  simp only [Real.norm_eq_abs]
  refine hs.tsum_le_tsum (fun i => ?_) ((summable_near h0 h1 j).mul_right C)
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_left (hf i) (pow_nonneg h0 _)

/-- Moving the centre by `m` steps costs at most `ρ⁻¹ ^ m`. -/
theorem average_shift (h0 : 0 < ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i) (hC : ∀ i, |f i| ≤ C)
    (j k : ℕ) : ρ ^ Nat.dist j k * average ρ f k ≤ average ρ f j := by
  rw [average, ← tsum_mul_left]
  refine ((summable_average h0.le h1 hC k).mul_left _).tsum_le_tsum (fun i => ?_)
    (summable_average h0.le h1 hC j)
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1.le ?_) (hf i)
  simp only [Nat.dist]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
