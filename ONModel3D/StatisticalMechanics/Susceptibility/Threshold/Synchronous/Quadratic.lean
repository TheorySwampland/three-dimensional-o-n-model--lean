module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Square
import MaximalCorrelation.Covariance

/-! The whole signed magnetic window enters one synchronous square.
After the replicas separate, its linear coefficient contains the
determinant of the ordinary and remote readings, with the same weight
for the two terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Reading)

def determinant (W : Reading) : ℝ :=
  E ν W * cov ν (X * W) Y - cov ν W Y * E ν (X * W)

theorem pair_difference_tensor (W : Reading) :
    pair ν (difference X * difference Y * tensor W W) = 2 * determinant ν X Y W := by
  have h : difference X * difference Y * tensor W W =
      tensor (X*W*Y) W + tensor W (X*W*Y) - tensor (X*W) (W*Y) - tensor (W*Y) (X*W) := by
    ext z
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      difference,LinearMap.coe_mk,AddHom.coe_mk,tensor,ContinuousMap.coe_mk]
    ring
  rw [h,map_sub,map_sub,map_add,pair_tensor,pair_tensor,pair_tensor,pair_tensor]
  unfold determinant cov
  ring

theorem pair_difference :
    pair ν (difference X * difference Y) = 2 * cov ν X Y := by
  have h : tensor 1 1 = 1 := by ext; simp [tensor]
  simpa only [h,mul_one,determinant,cov,E_one,one_mul,sub_self,zero_mul,sub_zero] using
    pair_difference_tensor ν X Y 1

variable {J : Type} [Fintype J] (q : J → XY.Charge Site) (a : J → ℝ)

/-- This is the quadratic coefficient itself, including all cross terms
between distinct summands. -/
def second : ℝ :=
  pair ν (difference X * difference Y * (Replica.plus q a * Replica.minus q a))

theorem linear :
    Replica.plus q a + Replica.minus q a =
      (2:ℝ) • ∑ j, a j • tensor (cosine (q j)) (cosine (q j)) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [ContinuousMap.add_apply,Replica.linear]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,tensor,ContinuousMap.coe_mk,
    smul_eq_mul,cosine_apply,Homeomorph.apply_symm_apply,XY.realTest,mul_one,mul_assoc]

theorem polynomial (t : ℝ) :
    pair ν (difference X * difference Y * Replica.insert q a t) =
      2 * cov ν X Y + 4*t * (∑ j, a j * determinant ν X Y (cosine (q j))) +
        t^2 * second ν X Y q a := by
  have hi : Replica.insert q a t = 1 + t • (Replica.plus q a + Replica.minus q a) +
      (t^2) • (Replica.plus q a * Replica.minus q a) := by
    ext z
    simp only [Replica.insert,ContinuousMap.mul_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
    ring
  rw [hi,linear]
  simp only [mul_add,mul_one,mul_smul_comm,Finset.mul_sum,map_add,map_smul,map_sum,
    smul_eq_mul,pair_difference,pair_difference_tensor,second]
  congr 2
  ring

variable {X Y} {β : ℝ}

theorem cov_nonneg (hβ : 0 ≤ β) (hX : Positive X) (hY : Positive Y) :
    0 ≤ cov (XY.freeState β) X Y := by
  have h := replica_nonneg hβ hX hY Replica.square_one
  rw [mul_one,pair_difference] at h
  exact nonneg_of_mul_nonneg_right h zero_lt_two

theorem quadratic_nonneg (hβ : 0 ≤ β) (hX : Positive X) (hY : Positive Y) (t : ℝ) :
    0 ≤ 2 * cov (XY.freeState β) X Y +
      4*t * (∑ j, a j * determinant (XY.freeState β) X Y (cosine (q j))) +
      t^2 * second (XY.freeState β) X Y q a := by
  rw [← polynomial]
  exact replica_nonneg hβ hX hY (Replica.square_insert q a t)

/-- Discriminant inequality for the complete weighted linear term. -/
theorem determinant_sq (hβ : 0 ≤ β) (hX : Positive X) (hY : Positive Y) :
    2 * (∑ j, a j * determinant (XY.freeState β) X Y (cosine (q j)))^2 ≤
      cov (XY.freeState β) X Y * second (XY.freeState β) X Y q a := by
  let L := ∑ j, a j * determinant (XY.freeState β) X Y (cosine (q j))
  have h : (2 * L)^2 ≤ second (XY.freeState β) X Y q a * (2 * cov (XY.freeState β) X Y) := by
    apply QFTInfra.LatticeMaximalCorrelation.sq_le_of_quadratic
    intro t
    have ht := quadratic_nonneg q a hβ hX hY t
    change 0 ≤ 2 * cov (XY.freeState β) X Y + 4*t * L + t^2 * second (XY.freeState β) X Y q a at ht
    linarith only [ht]
  change 2 * L^2 ≤ _
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
