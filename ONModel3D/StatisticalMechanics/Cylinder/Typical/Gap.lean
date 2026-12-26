module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Distance
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Patch
import Mathlib.Tactic

/-! Mean distance from a block to the whole torus, via averages of translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram
open PhaseDiagram.Periodic (blockMean continuous_blockMean blockMoment)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X]
  {ρ : ProbabilityMeasure (PeriodicConfig N X)} {B : Finset X}

def gap (ρ : ProbabilityMeasure (PeriodicConfig N X)) (B : Finset X) :=
  ∫ σ, ‖blockMean B σ - torusMean σ‖ ∂ρ.toMeasure

theorem integrated {I : Type} {A : Finset I} (hA : A.Nonempty)
    (d : I → X) {f : PeriodicConfig N X → SpinSpace N}
    (he : ∀ σ, f σ = (A.card : ℝ)⁻¹ • ∑ i ∈ A, blockMean B (torusShift (d i) σ))
    {r : ℝ} (hc : ∀ i ∈ A, cost ρ B (d i) ≤ r) :
    (∫ σ, ‖blockMean B σ - f σ‖ ∂ρ.toMeasure) ≤ r := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  let g (i : I) (σ : PeriodicConfig N X) := ‖blockMean B σ - blockMean B (torusShift (d i) σ)‖
  have hi (i) (_ : i ∈ A) : Integrable (g i) ρ.toMeasure :=
    (continuous_cost N B (d i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((integrable_finsetSum _ hi).const_mul (A.card : ℝ)⁻¹) (.of_forall fun σ => ?_)).trans ?_
  · have hid : blockMean B σ - f σ = (A.card : ℝ)⁻¹ •
        ∑ i ∈ A, (blockMean B σ - blockMean B (torusShift (d i) σ)) := by
      rw [he, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
        inv_smul_smul₀ ha.ne']
    dsimp only
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  · rw [integral_const_mul, integral_finsetSum _ hi, inv_mul_le_iff₀ ha]
    refine (sum_le_sum hc).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]

theorem whole_identity (hB : B.Nonempty) (σ : PeriodicConfig N X) :
    torusMean σ = ((univ : Finset X).card : ℝ)⁻¹ •
      ∑ i : X, blockMean B (torusShift i σ) := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have he (x : X) : ∑ i, (torusShift i σ x).val = ∑ i, (σ i).val :=
    Equiv.sum_comp (Equiv.addRight x) (fun i => (σ i).val)
  rw [torusMean, card_univ]
  simp only [blockMean, ← smul_sum]
  rw [sum_comm]
  simp only [he, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hb.ne']

theorem gap_le (hB : B.Nonempty) {r : ℝ} (hc : ∀ x, cost ρ B x ≤ r) :
    gap ρ B ≤ r :=
  integrated univ_nonempty id (whole_identity hB) (fun i _ => hc i)

theorem gap_add {B' : Finset X} {I : Type} {A : Finset I} (hA : A.Nonempty)
    (d : I → X)
    (he : ∀ σ : PeriodicConfig N X,
      blockMean B' σ = (A.card : ℝ)⁻¹ • ∑ i ∈ A, blockMean B (torusShift (d i) σ))
    {r : ℝ} (hc : ∀ i ∈ A, cost ρ B (d i) ≤ r) :
    gap ρ B ≤ r + gap ρ B' := by
  have hi := ((continuous_blockMean N B).sub (continuous_blockMean N B')).norm
    |>.integrable_of_hasCompactSupport (μ := ρ.toMeasure) (.of_compactSpace _)
  have hj := ((continuous_blockMean N B').sub (continuous_torusMean N X)).norm
    |>.integrable_of_hasCompactSupport (μ := ρ.toMeasure) (.of_compactSpace _)
  refine le_trans ?_ (add_le_add (integrated hA d he hc) le_rfl)
  unfold gap
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hj)
    (.of_forall fun σ => norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans_eq ?_
  exact integral_add hi hj

theorem block_le (N : ℕ+) (β : ℝ) (p : Site →+ X) (s : ℝ)
    {A : Finset Site} (hp : Set.InjOn p (A : Set Site)) [DecidableEq X] :
    blockMoment A (state N β p s) ≤ moment N β p s + 2 * gap (law N β p s) (A.image p) := by
  let B := A.image p
  have hi := ((continuous_torusMean N X).norm.pow 2).integrable_of_hasCompactSupport
    (μ := (law N β p s).toMeasure) (.of_compactSpace _)
  have hj := ((continuous_blockMean N B).sub (continuous_torusMean N X)).norm.const_mul 2
    |>.integrable_of_hasCompactSupport (μ := (law N β p s).toMeasure) (.of_compactSpace _)
  have he (σ : PeriodicConfig N X) : blockMean A (extendPeriod p σ) = blockMean B σ := by
    rw [blockMean, blockMean, show B = A.image p from rfl, card_image_of_injOn hp, sum_image hp]
    rfl
  rw [blockMoment, state, integral_periodLaw _ _ (F := fun σ => ‖blockMean A σ‖ ^ 2)
    ((continuous_blockMean N A).norm.pow 2), moment, gap, ← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.add hj)
    (.of_forall fun σ => ?_)).trans_eq (integral_add hi hj)
  change ‖blockMean A (extendPeriod p σ)‖^2 ≤ ‖torusMean σ‖^2 + 2 * ‖blockMean B σ - torusMean σ‖
  rw [he]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (square_distance _ _ (block_bound B σ) (mean_bound σ)))


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
