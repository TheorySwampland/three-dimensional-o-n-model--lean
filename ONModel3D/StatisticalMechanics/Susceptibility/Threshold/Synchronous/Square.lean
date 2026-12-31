module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square
import Mathlib.MeasureTheory.Integral.Prod

/-! Ginibre's replica inequality in the free law at any nonnegative
inverse temperature. Both endpoints may be centered independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory Filter PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
open QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

abbrev Double := Replica.Reading Site

variable {β : ℝ} {X Y : Reading} {K : Double}

/-- The two replicas have the original probability law independently. -/
def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) : Double →ₗ[ℝ] ℝ :=
  (Lattice.evaluation ν).toLinearMap

theorem pair_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : Double) :
    pair ν K = ∫ z, K (XY.points Site z.1, XY.points Site z.2)
      ∂ν.toMeasure.prod ν.toMeasure := rfl

theorem square_nonneg (hβ : 0 ≤ β) (hK : Replica.Square K) :
    0 ≤ pair (XY.freeState β) K := by
  have ht := XY.tendsto_freeLaw hβ eventually_subset_box
  exact ge_of_tendsto (((Lattice.continuous_average K).tendsto _).comp ht)
    (Eventually.of_forall fun n => Lattice.finite_nonneg hβ (box n) hK)

def difference : Reading →ₗ[ℝ] Double where
  toFun X := ⟨fun z => X ((XY.points Site).symm z.1) - X ((XY.points Site).symm z.2),
    (X.continuous.comp ((XY.points Site).symm.continuous.comp continuous_fst)).sub
      (X.continuous.comp ((XY.points Site).symm.continuous.comp continuous_snd))⟩
  map_add' X Y := by ext; simp only [ContinuousMap.add_apply,ContinuousMap.coe_mk]; ring
  map_smul' c X := by ext; simp only [ContinuousMap.smul_apply,ContinuousMap.coe_mk,
    smul_eq_mul,mul_sub]; rfl

theorem difference_apply (X : Reading) (σ τ : SpinConfiguration 2) :
    difference X (XY.points Site σ, XY.points Site τ) = X σ - X τ := by
  change X ((XY.points Site).symm (XY.points Site σ)) -
    X ((XY.points Site).symm (XY.points Site τ)) = _
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

theorem difference_one : difference 1 = 0 := by
  ext z
  exact sub_self (1 : ℝ)

theorem difference_cosine (p : XY.Charge Site) :
    difference (cosine p) = (2 : ℝ) • Replica.difference p := by
  ext z
  change cosine p ((XY.points Site).symm z.1) - cosine p ((XY.points Site).symm z.2) =
    2 * ((XY.re (p z.1 * 1) - XY.re (p z.2 * 1)) / 2)
  rw [cosine_apply,cosine_apply,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,
    mul_one,mul_one,mul_div_cancel₀ _ two_ne_zero]

private theorem Positive.lift_nonneg (hX : Positive X) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (K : Double) (hK : ∀ p, 0 ≤ pair ν (Replica.difference p * K)) :
    0 ≤ pair ν (difference X * K) := by
  obtain ⟨X,hX,c,rfl⟩ := hX
  rw [map_add,map_smul,difference_one,smul_zero,add_zero]
  induction hX with
  | zero => rw [map_zero,zero_mul,map_zero]
  | add _ _ ih ij => rw [map_add,add_mul,map_add]; exact add_nonneg ih ij
  | smul hc _ ih =>
    rw [map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
    exact mul_nonneg hc ih
  | cosine p =>
    rw [difference_cosine,smul_mul_assoc,map_smul,smul_eq_mul]
    exact mul_nonneg zero_le_two (hK p)

/-- The insertion is a square in the half-sum and half-difference
coordinates. Its representing function can have either sign. -/
theorem replica_nonneg (hβ : 0 ≤ β) (hX : Positive X) (hY : Positive Y)
    (hK : Replica.Square K) :
    0 ≤ pair (XY.freeState β) (difference X * difference Y * K) := by
  rw [mul_assoc]
  refine hX.lift_nonneg _ _ fun p => ?_
  rw [mul_left_comm]
  refine hY.lift_nonneg _ _ fun q => ?_
  exact square_nonneg hβ ((Replica.square_difference q).mul ((Replica.square_difference p).mul hK))

/-- Product reading used in the linear coefficient. -/
def tensor (X Y : Reading) : Double :=
  ⟨fun z => X ((XY.points Site).symm z.1) * Y ((XY.points Site).symm z.2),
    (X.continuous.comp ((XY.points Site).symm.continuous.comp continuous_fst)).mul
      (Y.continuous.comp ((XY.points Site).symm.continuous.comp continuous_snd))⟩

theorem pair_tensor (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Reading) :
    pair ν (tensor X Y) = E ν X * E ν Y := by
  simp only [pair_apply,tensor,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
  exact integral_prod_mul X Y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
