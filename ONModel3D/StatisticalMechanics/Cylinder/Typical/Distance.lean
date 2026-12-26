module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Gradient
import Mathlib.Tactic

/-! The mean distance between translates of a block is subadditive in the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram
open PhaseDiagram.Periodic (blockMean continuous_blockMean)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open Cylinder.Periodic (T)

variable {N L : ℕ+} {X : Type} [AddCommGroup X]

def cost (ρ : ProbabilityMeasure (PeriodicConfig N X)) (B : Finset X) (x : X) :=
  ∫ σ, ‖blockMean B σ - blockMean B (torusShift x σ)‖ ∂ρ.toMeasure

theorem continuous_cost (N : ℕ+) (B : Finset X) (x : X) :
    Continuous (fun σ : PeriodicConfig N X => ‖blockMean B σ - blockMean B (torusShift x σ)‖) :=
  ((continuous_blockMean N B).sub
    ((continuous_blockMean N B).comp (continuous_torusShift N x))).norm

variable [Fintype X] {ρ : ProbabilityMeasure (PeriodicConfig N X)}

omit [Fintype X] in
theorem cost_zero (B : Finset X) : cost ρ B 0 = 0 := by
  have he (σ : PeriodicConfig N X) : torusShift 0 σ = σ := by ext; simp [torusShift]
  simp [cost, he]

theorem cost_add (hρ : StationaryPeriod ρ) (B : Finset X) (x y : X) :
    cost ρ B (x+y) ≤ cost ρ B x + cost ρ B y := by
  have he (σ : PeriodicConfig N X) : torusShift y (torusShift x σ) = torusShift (x+y) σ := by
    ext; simp [torusShift, add_assoc]
  have hi := (continuous_cost N B x).integrable_of_hasCompactSupport
    (μ := ρ.toMeasure) (.of_compactSpace _)
  have hj := ((continuous_cost N B y).comp (continuous_torusShift N x)).integrable_of_hasCompactSupport
    (μ := ρ.toMeasure) (.of_compactSpace _)
  dsimp only [Function.comp_def] at hj
  rw [cost, cost, cost, ← hρ.integral_shift x (continuous_cost N B y), ← integral_add hi hj]
  refine integral_mono ((continuous_cost N B (x+y)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hi.add hj) fun σ => ?_
  simp only [he]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem cost_nsmul (hρ : StationaryPeriod ρ) (B : Finset X) (n : ℕ) (x : X) :
    cost ρ B (n • x) ≤ n * cost ρ B x := by
  induction n with
  | zero => simp [cost_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (cost_add hρ _ _ _).trans (add_le_add ih le_rfl)

theorem norm_sum_coord (x : SpinSpace N) : ‖x‖ ≤ ∑ c, |x c| := by
  have he : x = ∑ i, EuclideanSpace.single i (x i) := by
    ext j
    change x j = (∑ i, EuclideanSpace.single i (x i)) j
    rw [show (∑ i, EuclideanSpace.single i (x i)) j =
      ∑ i, EuclideanSpace.single i (x i) j from
        map_sum (EuclideanSpace.proj j : SpinSpace N →L[ℝ] ℝ)
          (fun i => EuclideanSpace.single i (x i)) _]
    simp [EuclideanSpace.single, PiLp.single_apply]
  conv_lhs => rw [he]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

def coefficient (N : ℕ+) (β : ℝ) := (N.val : ℝ) * (3 + 1 / (2 * β))

theorem coefficient_pos (N : ℕ+) {β : ℝ} (hβ : 0 < β) : 0 < coefficient N β := by
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  unfold coefficient
  positivity

theorem cost_step {β : ℝ} {n : ℕ} [NeZero n] (N : ℕ+) (hβ : 0 < β)
    (hn : Even n) (hL : Even L.val) (s : ℝ) (j : Fin 3) {B : Finset (T n L)} (hB : B.Nonempty) :
    cost (law N β (prismMap n L.val) s) B (step (prismMap n L.val) j) ≤
      coefficient N β * (√((B.card : ℝ)⁻¹) + fluctuation (T n L) s) := by
  let u := step (prismMap n L.val) j
  let μ := (law N β (prismMap n L.val) s).toMeasure
  let f (c : Fin N) (σ : PeriodicConfig N (T n L)) :=
    |blockMean B σ c - blockMean B (torusShift u σ) c|
  have hi (c : Fin N) (_ : c ∈ univ) : Integrable (f c) μ := by
    have hc : Continuous (f c) := by
      have hb := (EuclideanSpace.proj c : SpinSpace N →L[ℝ] ℝ).continuous.comp
        (continuous_blockMean N B)
      exact (hb.sub (hb.comp (continuous_torusShift N u))).abs
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono ((continuous_cost N B u).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_finsetSum _ hi) fun σ => ?_).trans ?_
  · exact norm_sum_coord _
  · rw [integral_finsetSum _ hi]
    refine (sum_le_sum fun c _ => gradient hβ hn hL s c j hB).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, coefficient, mul_assoc]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
