module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotor

/-! The weight of imaginary rotations read in the first angular block of a
two-block spin. At fixed radii its mean grows with the radii and with every
field in the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram FixedCenter.Large.Plane
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison (radius bondStrength)
open scoped unitInterval


/-- The oriented area of two plane vectors. -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

section

variable {V E : Type} [Fintype E]

/-- The real part of the weight which moves the angle across the edge `e` by the
imaginary amount `t e`. -/
def bend (x y : E → V) (K t : E → ℝ) (z : V → ℝ × ℝ) : ℝ :=
  (Complex.exp (((∑ e, K e * (Real.cosh (t e) - 1) * pair (z (x e)) (z (y e)) : ℝ) : ℂ) +
    Complex.I * ((∑ e, K e * Real.sinh (t e) * cross (z (x e)) (z (y e)) : ℝ) : ℂ))).re

theorem continuous_bend (x y : E → V) (K t : E → ℝ) : Continuous (bend x y K t) := by
  unfold bend pair cross
  fun_prop

theorem bend_radius (x y : E → V) (K t : E → ℝ) (u : V → I) (z : V → ℝ × ℝ) :
    bend x y K t (fun v => radius u v • z v) = bend x y (bondStrength x y K u) t z := by
  have hp (v w : V) : pair (radius u v • z v) (radius u w • z w) =
      radius u v * radius u w * pair (z v) (z w) := by
    simp only [pair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hc (v w : V) : cross (radius u v • z v) (radius u w • z w) =
      radius u v * radius u w * cross (z v) (z w) := by
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h1 : ∑ e, K e * (Real.cosh (t e) - 1) * pair (radius u (x e) • z (x e))
      (radius u (y e) • z (y e)) =
        ∑ e, bondStrength x y K u e * (Real.cosh (t e) - 1) * pair (z (x e)) (z (y e)) :=
    Finset.sum_congr rfl fun e _ => by rw [hp, bondStrength]; ring
  have h2 : ∑ e, K e * Real.sinh (t e) * cross (radius u (x e) • z (x e))
      (radius u (y e) • z (y e)) =
        ∑ e, bondStrength x y K u e * Real.sinh (t e) * cross (z (x e)) (z (y e)) :=
    Finset.sum_congr rfl fun e _ => by rw [hc, bondStrength]; ring
  rw [bend, h1, h2]
  rfl

end

/-- The comparison needed of the angular law in the plane of the rotation. -/
structure Bends (P : Sector) : Prop where
  mono : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V) {J : E → ℝ} {h : V → ℝ},
    0 ≤ J → 0 ≤ h → ∀ t : E → ℝ, Monotone fun u =>
      average P.μ P.dir x y J h (fun z => bend x y (bondStrength x y J u) t (P.dir ∘ z)) u
  assoc : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V) {J : E → ℝ} {h : V → ℝ},
    0 ≤ J → 0 ≤ h → ∀ (t : E → ℝ) (i : V) u,
      average P.μ P.dir x y J h (fun z => bend x y (bondStrength x y J u) t (P.dir ∘ z)) u *
          average P.μ P.dir x y J h (face P.dir i) u ≤
        average P.μ P.dir x y J h (fun z => bend x y (bondStrength x y J u) t (P.dir ∘ z) *
          face P.dir i z) u

variable {V E : Type} [Fintype E]

private theorem bend_rotor (x y : E → V) [Fintype V] (J : E → ℝ) (h : V → ℝ) (t : E → ℝ)
    (u : V → I) (z : V → Circle) :
    bend x y (bondStrength x y J u) t (rotorDir ∘ z) *
        XY.angleWeight (rotorCharge x y) (strength x y J h u) 1 z =
      (tableWeight (rotorCharge x y) (strength x y J h u) (Sum.elim t 0) z).re := by
  have hr (a b : Circle) : XY.re (a/b) = pair (rotorDir a) (rotorDir b) := XY.real_div a b
  have hi (a b : Circle) : XY.im (a/b) = -cross (rotorDir a) (rotorDir b) := by
    simp only [XY.im, cross, rotorDir, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [bend, XY.angleWeight, ← Complex.re_mul_ofReal, Complex.ofReal_exp, ← Complex.exp_add,
    tableWeight]
  refine congrArg (fun w : ℂ => (Complex.exp w).re) ?_
  simp only [Fintype.sum_sum_type, strength, rotorCharge, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, mul_one, Pi.zero_apply]
  have h1 (e : E) : (XY.evaluation (x e) / XY.evaluation (y e)) z = z (x e) / z (y e) := rfl
  have h2 (i : V) : XY.evaluation i z = z i := rfl
  simp only [shifted, h1, h2, hr, hi, Real.cosh_zero, Real.sinh_zero, Function.comp_apply]
  push_cast
  simp only [zero_mul, mul_zero, sub_zero, one_mul, Finset.mul_sum, ← add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun e _ => ?_)
  ring

omit [Fintype E] in
private theorem weight_zero {F : Type} [Fintype F] (q : F → XY.Charge V) (A : F → ℝ)
    (z : V → Circle) : (tableWeight q A 0 z).re = XY.angleWeight q A 1 z := by
  have h : tableWeight q A 0 z = (XY.angleWeight q A 1 z : ℂ) := by
    simp [tableWeight, shifted, XY.angleWeight]
  rw [h, Complex.ofReal_re]

theorem bends_rotors : Bends rotors := by
  constructor
  · intro V E _ _ x y J h hJ hh t u v huv
    have he (w : V → I) : average rotors.μ rotors.dir x y J h
        (fun z => bend x y (bondStrength x y J w) t (rotors.dir ∘ z)) w =
          (tablePartition (rotorCharge x y) (strength x y J h w) (Sum.elim t 0)).re /
            XY.partition (rotorCharge x y) (strength x y J h w) 1 := by
      refine (rotor_average x y (J := J) (h := h) _ w).trans ?_
      simp only [XY.angleAverage]
      rw [re_tablePartition]
      refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => ?_))
      exact bend_rotor x y J h t w z
    dsimp only
    rw [he, he]
    exact table_ratio_mono _ (strength_nonneg x y hJ hh u) (monotone_strength x y hJ hh huv) _
  · intro V E _ _ x y J h hJ hh t i u
    let q := rotorCharge x y
    let A := strength x y J h u
    have hp : 0 < XY.partition q A 1 := XY.partition_pos _ _ _
    have h1 := shifted_association q (strength_nonneg x y hJ hh u) (Sum.elim t 0)
      (XY.evaluation i) 0
    have hs (z : V → Circle) : shifted (XY.evaluation i) 0 z = ((XY.re (z i) : ℝ) : ℂ) := by
      simp only [shifted, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, Complex.ofReal_zero,
        mul_zero, sub_zero]
      rfl
    have ci : Continuous (fun z : V → Circle => XY.re (z i)) :=
      XY.continuous_re.comp (continuous_apply i)
    have h2 (a : E ⊕ V → ℝ) : (∫ z, shifted (XY.evaluation i) 0 z * tableWeight q A a z
        ∂XY.product V).re = ∫ z, XY.re (z i) * (tableWeight q A a z).re ∂XY.product V := by
      simp only [hs]
      have hint : Integrable (fun z : V → Circle => ((XY.re (z i) : ℝ) : ℂ) * tableWeight q A a z)
          (XY.product V) := ((Complex.continuous_ofReal.comp ci).mul
            (continuous_tableWeight q A a)).integrable_of_hasCompactSupport (.of_compactSpace _)
      refine (integral_re hint).symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      exact Complex.re_ofReal_mul _ _
    have h3 (z : V → Circle) : (tableWeight q A 0 z).re = XY.angleWeight q A 1 z := weight_zero q A z
    have e1 : average rotors.μ rotors.dir x y J h
        (fun z => bend x y (bondStrength x y J u) t (rotors.dir ∘ z)) u =
          (tablePartition q A (Sum.elim t 0)).re / XY.partition q A 1 := by
      refine (rotor_average x y (J := J) (h := h) _ u).trans ?_
      simp only [XY.angleAverage]
      rw [re_tablePartition]
      exact congrArg (· / _) (integral_congr_ae (ae_of_all _ (bend_rotor x y J h t u)))
    have e2 : average rotors.μ rotors.dir x y J h (face rotors.dir i) u =
        (∫ z, XY.re (z i) * XY.angleWeight q A 1 z ∂XY.product V) / XY.partition q A 1 :=
      rotor_average x y (J := J) (h := h) _ u
    have e3 : average rotors.μ rotors.dir x y J h (fun z =>
        bend x y (bondStrength x y J u) t (rotors.dir ∘ z) * face rotors.dir i z) u =
          (∫ z, XY.re (z i) * (tableWeight q A (Sum.elim t 0) z).re ∂XY.product V) /
            XY.partition q A 1 := by
      refine (rotor_average x y (J := J) (h := h) _ u).trans ?_
      refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => ?_))
      dsimp only
      rw [← bend_rotor x y J h t u z]
      change bend x y (bondStrength x y J u) t (rotorDir ∘ z) * XY.re (z i) * _ = _
      ring
    rw [h2, h2] at h1
    simp only [h3] at h1
    rw [e1, e2, e3, div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
    calc
      _ = (tablePartition q A (Sum.elim t 0)).re *
          (∫ z, XY.re (z i) * XY.angleWeight q A 1 z ∂XY.product V) * XY.partition q A 1 := rfl
      _ ≤ (XY.partition q A 1 * ∫ z, XY.re (z i) * (tableWeight q A (Sum.elim t 0) z).re
          ∂XY.product V) * XY.partition q A 1 := mul_le_mul_of_nonneg_right h1 hp.le
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
