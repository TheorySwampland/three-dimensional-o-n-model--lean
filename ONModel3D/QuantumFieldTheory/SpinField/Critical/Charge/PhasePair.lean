module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordGraph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary

/-! On a fixed transverse projection the remaining phases have
ferromagnetic XY couplings. The two real coordinates are the half-sum
of two characters with nonnegative unnormalized coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace ComplexConjugate

theorem integral_re_pair_nonneg {V E : Type} [Fintype V] [Fintype E]
    (q : E → XY.Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (u v : V) :
    0 ≤ ∫ z, XY.re (z u) * XY.re (z v) * XY.angleWeight q A 1 z ∂XY.product V := by
  let p := XY.evaluation u * XY.evaluation v
  let r := XY.evaluation u / XY.evaluation v
  have hi (a : XY.Charge V) :
      Integrable (fun z => XY.re (a z) * XY.angleWeight q A 1 z) (XY.product V) :=
    ((XY.continuous_re.comp (map_continuous a)).mul
      (XY.continuous_angleWeight q A 1)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp := add_nonneg (XY.coefficient_nonneg q hA p) (XY.coefficient_nonneg q hA r)
  rw [XY.coefficient,XY.coefficient,← integral_add (hi p) (hi r)] at hp
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [← integral_const_mul]
  refine hp.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  change XY.re (z u * z v) * _ + XY.re (z u / z v) * _ = _
  rw [XY.real_mul,XY.real_div]
  ring

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T]

def phaseEdge (π : Site →+ T) (e : T × Fin 3) : XY.Charge T :=
  XY.evaluation e.1 / XY.evaluation (target π e)

def phaseCoupling (β : ℝ) (π : Site →+ T) (x : T → Disc i j) (e : T × Fin 3) : ℝ :=
  β * (discRadius (x e.1) * discRadius (x (target π e)))

theorem phaseCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (π : Site →+ T) (x : T → Disc i j)
    (e : T × Fin 3) : 0 ≤ phaseCoupling β π x e :=
  mul_nonneg hβ (mul_nonneg (discRadius_nonneg _) (discRadius_nonneg _))

variable [Fintype T]

def transverseEnergy (π : Site →+ T) (x : T → Disc i j) : ℝ :=
  ∑ e : T × Fin 3, ⟪(x e.1).val,(x (target π e)).val⟫_ℝ

omit [Fintype T] in
theorem phaseEdge_re (π : Site →+ T) (e : T × Fin 3) (z : T → Circle) :
    XY.re (phaseEdge π e z) = ((z e.1 : ℂ) * conj (z (target π e) : ℂ)).re := by
  change XY.re (z e.1 / z (target π e)) = _
  rw [XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]

theorem weight_joined (h : i ≠ j) (β : ℝ) (π : Site →+ T)
    (x : T → Disc i j) (z : T → Circle) :
    torusWeight β π (joined T h (x,z)) =
      Real.exp (β * transverseEnergy π x) *
        XY.angleWeight (phaseEdge π) (phaseCoupling β π x) 1 z := by
  simp only [torusWeight,torusEnergy,joined,inner_joinSpin,XY.angleWeight,Pi.one_apply,mul_one,
    phaseEdge_re,phaseCoupling,transverseEnergy,Fintype.sum_prod_type,target,Finset.sum_add_distrib,
    ← Real.exp_add,mul_add,Finset.mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
