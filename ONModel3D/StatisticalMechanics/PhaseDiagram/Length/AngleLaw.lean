module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.ChargeBound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Law
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The conditional angle law in a fixed projection, charge-axis.md,
lines 14–22 and 50–57. The transverse energy cancels from the normalized
law. Only crossing bonds use the exterior angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.Critical.Activation (Record)
open QuantumFieldTheory.SpinField.Critical.Charge (Disc joinSpin joined)
open QuantumFieldTheory.SpinField.Critical.Amplitude
  (alignedExterior circleLaw coupling inside length length_nonneg)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {D : Finset Site}

/-- A planar exterior configuration, also defined when the radius is zero. -/
def exteriorAngle (i j : Fin N) (τ : SpinConfiguration N) : SpinConfiguration 2 :=
  fun x => XY.point.symm (Circle.exp (Charge.coord i j (τ x)).arg)

theorem join_exteriorAngle (hij : i ≠ j) (τ : SpinConfiguration N) (x : Site) :
    joinSpin hij (Charge.spinProj i j (τ x), XY.point (exteriorAngle i j τ x)) = τ x := by
  have hr : Charge.discRadius (Charge.spinProj i j (τ x)) = ‖Charge.coord i j (τ x)‖ := by
    rw [Charge.discRadius, ← Charge.norm_coord_sq hij, Real.sqrt_sq (norm_nonneg _)]
  apply Subtype.ext
  change Charge.assemble i j (Charge.transverse i j (τ x).val)
    ((Charge.discRadius (Charge.spinProj i j (τ x)) : ℂ) *
      (XY.point (exteriorAngle i j τ x) : ℂ)) = _
  rw [hr, exteriorAngle, Homeomorph.apply_symm_apply, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]
  exact Charge.assemble_transverse_planar i j (τ x).val

private theorem fill_eq_join (hij : i ≠ j) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x))) (z : ↥D → Circle) (x : Site) :
    fillRegion D τ (joined (↥D) hij (inside D U, z)) x =
      joinSpin hij (U x, XY.inside D x z * XY.outside D θ x) := by
  by_cases hx : x ∈ D
  · simp only [fillRegion, dite_eq_left hx, XY.inside, XY.outside, ite_eq_left hx, mul_one]
    rfl
  · simp only [fillRegion, dite_eq_right hx, XY.inside, XY.outside, ite_eq_right hx, hout x hx]
    simp

private theorem real_mul_conj (u v : Circle) : (u.val * conj v.val).re = XY.re (u / v) := by
  rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem weight_circle_factor (hij : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x))) (z : ↥D → Circle) :
    weight β D (fun x => (τ x).val) (joined (↥D) hij (inside D U, z)) =
      Real.exp (β * ∑ e : ↥(incidentBonds D), ⟪(U e.val.1).val, (U (target e.val)).val⟫_ℝ) *
        XY.angleWeight (XY.bondCharge D) (coupling β D (length U)) (XY.bondPhase D θ) z := by
  have he (e : ↥(incidentBonds D)) :
      XY.inside D e.val.1 z * XY.outside D θ e.val.1 /
        (XY.inside D (target e.val) z * XY.outside D θ (target e.val)) =
          XY.bondCharge D e z * XY.bondPhase D θ e := by
    rw [mul_div_mul_comm]
    rfl
  rw [weight_fill, ← Finset.sum_coe_sort]
  change Real.exp (β * ∑ e : ↥(incidentBonds D),
    ⟪(fillRegion D τ (joined (↥D) hij (inside D U, z)) e.val.1).val,
      (fillRegion D τ (joined (↥D) hij (inside D U, z)) (target e.val)).val⟫_ℝ) = _
  simp only [fill_eq_join hij D U τ θ hout, Charge.inner_joinSpin, real_mul_conj, he,
    XY.angleWeight, coupling, length, Finset.sum_add_distrib, ← Real.exp_add,
    mul_add, Finset.mul_sum, mul_assoc]

/-- The given exterior only has to agree with the specified projection
and phases away from the update region. -/
theorem integral_circleLaw_of_exterior (hij : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x))) (F : (↥D → Circle) → ℝ) :
    (∫ z, F z ∂(circleLaw hij β τ (inside D U)).toMeasure) =
      XY.angleAverage (XY.bondCharge D) (coupling β D (length U)) (XY.bondPhase D θ) F := by
  have hp (z) : 0 < weight β D (fun x => (τ x).val) (joined (↥D) hij (inside D U, z)) :=
    Real.exp_pos _
  simp only [circleLaw, ProbabilityMeasure.coe_mk, integral_tilted, Real.exp_log (hp _)]
  simp only [weight_circle_factor hij β D U τ θ hout, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', XY.angleAverage, XY.partition, smul_eq_mul,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm, mul_div_assoc]

theorem integral_circleLaw_angle (hij : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (F : (↥D → Circle) → ℝ) :
    (∫ z, F z ∂(circleLaw hij β τ W).toMeasure) =
      XY.angleAverage (XY.bondCharge D) (coupling β D (length (Amplitude.extend τ W)))
        (XY.bondPhase D (exteriorAngle i j τ)) F := by
  have hs : inside D (Amplitude.extend τ W) = W := by
    funext x
    simp only [inside, Amplitude.extend, dite_eq_left x.property]
  have hout (x : Site) (hx : x ∉ D) :
      τ x = joinSpin hij (Amplitude.extend τ W x, XY.point (exteriorAngle i j τ x)) := by
    rw [Amplitude.extend, dite_eq_right hx]
    exact (join_exteriorAngle hij τ x).symm
  simpa only [hs] using
    integral_circleLaw_of_exterior hij β D (Amplitude.extend τ W) τ (exteriorAngle i j τ) hout F

theorem integral_circleLaw_aligned (hij : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (F : (↥D → Circle) → ℝ) :
    (∫ z, F z ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure) =
      XY.angleAverage (XY.bondCharge D) (coupling β D (length U)) 1 F := by
  refine (integral_circleLaw_of_exterior hij β D U (alignedExterior hij U) XY.aligned
    (fun x _ => ?_) F).trans (by rw [XY.aligned_bondPhase])
  simp only [XY.aligned, XY.point_axis, alignedExterior]

/-- Arbitrary exterior phases are dominated by aligned phases at the
same transverse projection. The test phase may also be arbitrary. -/
theorem circleLaw_le_aligned (hij : i ≠ j) (hβ : 0 ≤ β) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (p : XY.Charge ↥D) (a : Circle) :
    let U := Amplitude.extend τ W
    (∫ z, XY.realTest p a z ∂(circleLaw hij β τ W).toMeasure) ≤
      ∫ z, XY.realTest p 1 z ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure := by
  dsimp only
  rw [integral_circleLaw_angle, integral_circleLaw_aligned]
  exact XY.comparison _ (Amplitude.coupling_nonneg hβ D
    (length_nonneg (Amplitude.extend τ W))) (fun _ => le_rfl) _ _ _

theorem aligned_circleLaw_charge (hij : i ≠ j) (hβ : 0 ≤ β) (D : Finset Site)
    (U : Record i j) (p : XY.Charge ↥D) (l : ℕ) :
    let μ := (circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure
    let A := fun q : XY.Charge ↥D => ∫ z, XY.realTest q 1 z ∂μ
    A p ∈ Set.Icc (0 : ℝ) 1 ∧ A (p ^ l) ∈ Set.Icc (0 : ℝ) 1 ∧
      A p ^ (l ^ 2) ≤ A (p ^ l) := by
  dsimp only
  rw [integral_circleLaw_aligned, integral_circleLaw_aligned]
  exact aligned_charge_bound hβ D (length_nonneg U) p l

theorem aligned_circleLaw_site (hij : i ≠ j) (hβ : 0 ≤ β) (D : Finset Site)
    (U : Record i j) (x : ↥D) (l : ℕ) :
    let μ := (circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure
    (∫ z, (z x : ℂ).re ∂μ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ z, ((z x : ℂ) ^ l).re ∂μ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ z, (z x : ℂ).re ∂μ) ^ (l ^ 2) ≤ ∫ z, ((z x : ℂ) ^ l).re ∂μ := by
  have h₁ (z : ↥D → Circle) : XY.realTest (XY.evaluation x) 1 z = (z x : ℂ).re := by
    change XY.re (z x * 1) = _
    rw [mul_one]
    rfl
  have hl (z : ↥D → Circle) :
      XY.realTest (XY.evaluation x ^ l) 1 z = ((z x : ℂ) ^ l).re := by
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one, ContinuousMonoidHom.pow_apply,
      XY.re, Circle.coe_pow]
    rfl
  simpa only [h₁, hl] using aligned_circleLaw_charge hij hβ D U (XY.evaluation x) l

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
