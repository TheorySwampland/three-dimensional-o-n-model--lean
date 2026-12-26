module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Count.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Separate.Cross

/-! Recover a two-layer graph reading from arbitrary count tables,
with the conjugate sign order in the second layer. In the vacuum every
surviving pair of vertical counts has equal total size, so a simultaneous
sign change of the vertical field has no effect on the mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge Sector StatisticalMechanics.PhaseDiagram
open XY.Current (monomial monomial_apply)
open XY (evaluation)

variable {I E : Type}

theorem sheets_single_left [DecidableEq I] (i : I) :
    sheets (Pi.single i 1) (0 : I → ℕ) = Pi.single (true,i) 1 := by
  funext x
  rcases x with ⟨(_|_),j⟩ <;> simp [sheets,Pi.single_apply]

theorem sheets_single_right [DecidableEq I] (i : I) :
    sheets (0 : I → ℕ) (Pi.single i 1) = Pi.single (false,i) 1 := by
  funext x
  rcases x with ⟨(_|_),j⟩ <;> simp [sheets,Pi.single_apply]

variable [Fintype I]

theorem pack_sheets (p t : I → ℕ) (z : Sample I) :
    monomial evaluation (sheets p t) (pack I z) =
      monomial evaluation p z.1 * monomial evaluation t z.2 := by
  simp only [monomial_apply,Fintype.prod_prod_type,Fintype.prod_bool]
  rfl

theorem pack_pairPhase (p n s t : I → ℕ) (z : Sample I) :
    (monomial evaluation (sheets p t) / monomial evaluation (sheets n s)) (pack I z) =
      pairPhase p n s t z := by
  change monomial evaluation (sheets p t) (pack I z) /
    monomial evaluation (sheets n s) (pack I z) = _
  rw [pack_sheets,pack_sheets,mul_div_mul_comm]
  rfl

private theorem weight_neg (v : I → ℝ) (a : I → ℕ) :
    XY.Current.weight (-v) a = (-1 : ℝ) ^ Group.total a * XY.Current.weight v a := by
  rw [XY.Current.weight,XY.Current.weight,Group.total,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply,neg_pow,mul_div_assoc]

variable [Fintype E] (g : Graph I E)

theorem counted_signed (v : I → ℝ) (p n s t : I → ℕ) :
    counted g v p n s t = XY.coefficient (double g 0 le_rfl).charge (coupling g v)
      (monomial evaluation (sheets p t) / monomial evaluation (sheets n s)) / vacuum g 1 ^ 2 := by
  let q := monomial evaluation (sheets p t) / monomial evaluation (sheets n s)
  let F (z : Bool × I → Circle) :=
    XY.re (q z) * XY.angleWeight (double g 0 le_rfl).charge (coupling g v) 1 z
  have hc : Continuous F :=
    (XY.continuous_re.comp (map_continuous q)).mul (XY.continuous_angleWeight _ _ _)
  have hp := pack_preserving I
  rw [counted,mean,XY.coefficient]
  refine congrArg (· / vacuum g 1 ^ 2) ?_
  change _ = ∫ z, F z ∂XY.product (Bool × I)
  rw [← hp.map_eq,integral_map hp.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [F,q,pack_pairPhase,pack_weight,mul_assoc]

theorem counted_residual (v : I → ℝ) (hv : 0 ≤ v) (p n s t : I → ℕ) :
    counted g v p n s t =
      mass g v * residual (double g v hv) 1 (sheets p t) (sheets n s) := by
  rw [counted_signed,mass_eq g v hv,residual_one,XY.fourier]
  let G := double g v hv
  let q := monomial evaluation (sheets p t) / monomial evaluation (sheets n s)
  change XY.coefficient G.charge G.coupling q / vacuum g 1 ^ 2 =
    vacuum G 1 / vacuum g 1 ^ 2 * (XY.coefficient G.charge G.coupling q /
      XY.partition G.charge G.coupling 1)
  rw [show XY.partition G.charge G.coupling 1 = vacuum G 1 by rw [vacuum,Graph.weaken_one],
    div_mul_eq_mul_div,mul_div_cancel₀ _ (vacuum_pos G 1).ne']

theorem counted_nonneg (v : I → ℝ) (hv : 0 ≤ v) (p n s t : I → ℕ) :
    0 ≤ counted g v p n s t := by
  rw [counted_residual g v hv]
  exact mul_nonneg (mass_pos g v).le (residual_nonneg ..)

theorem counted_pair [DecidableEq I] (v : I → ℝ) (hv : 0 ≤ v) (i j : I) :
    counted g v (Pi.single i 1) 0 (Pi.single j 1) 0 =
      mass g v * response (double g v hv) 1 (true,i) (false,j) := by
  rw [counted_residual g v hv,sheets_single_left,sheets_single_right,residual_single]

theorem mass_neg (v : I → ℝ) : mass g (-v) = mass g v := by
  classical
  rw [mass_mix,mass_mix]
  refine tsum_congr fun m => ?_
  by_cases h : Group.total m.1 = Group.total m.2
  · rw [Group.rate,Group.rate,weight_neg,weight_neg,h,mul_mul_mul_comm
      ((-1 : ℝ) ^ Group.total m.2),← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  · simp only [Group.residual_unbalanced g h 1,zero_pow (by decide : 2 ≠ 0),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
