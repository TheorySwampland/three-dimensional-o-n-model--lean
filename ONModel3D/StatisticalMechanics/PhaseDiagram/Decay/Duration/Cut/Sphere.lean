module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Value
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Ferromagnetic vector models on a finite graph as mixtures of planar tables. The
transverse part of a uniform spin is uniform in the unit ball, and at a fixed transverse
configuration the phases form a planar model with the squared radii left over. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.Critical.Charge
open XY.Current (ratePower)

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E) {N : ℕ+} {i j : Fin N}

omit [Fintype I] in
/-- The energy of the vector model. -/
def spinEnergy (σ : I → Spin N) : ℝ :=
  ∑ e, g.coupling e * ⟪(σ (g.left e)).val, (σ (g.right e)).val⟫_ℝ

omit [Fintype I] in
/-- The energy of the transverse parts. -/
def drift (τ : I → Transverse i j) : ℝ :=
  ∑ e, g.coupling e * ⟪τ (g.left e), τ (g.right e)⟫_ℝ

/-- A polynomial of labels at given complex coordinates. -/
def planar (w : I → ℂ) : Poly I →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ≥0 ℂ) (Sum.elim w fun x => conj (w x))

/-- The squared radii left by a transverse configuration in the unit balls. -/
def radius (u : I → Disc i j) : I → ℝ := fun x => 1 - ‖(u x).val‖ ^ 2

omit [Fintype I] [Fintype E] in
theorem radius_nonneg (u : I → Disc i j) : 0 ≤ radius u := fun x =>
  sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (disc_norm_le (u x)))

omit [Fintype I] in
theorem continuous_spinEnergy : Continuous (spinEnergy (N := N) g) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((continuous_subtypeVal.comp (continuous_apply _)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply _)))

omit [Fintype I] in
theorem continuous_drift : Continuous (drift (i := i) (j := j) g) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((continuous_apply _).inner (𝕜 := ℝ) (continuous_apply _))

omit [Fintype I] in
theorem energy_joined (h : i ≠ j) (u : I → Disc i j) (z : I → Circle) :
    Real.exp (spinEnergy g (joined I h (u, z))) =
      Real.exp (drift g fun x => (u x).val) * XY.angleWeight g.charge (g.weaken (radius u)) 1 z := by
  rw [XY.angleWeight, ← Real.exp_add, spinEnergy, drift, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  have hr : XY.re (g.charge e z * (1 : E → Circle) e) =
      ((z (g.left e)).val * conj (z (g.right e)).val).re := by
    rw [Pi.one_apply, mul_one]
    change XY.re (z (g.left e) / z (g.right e)) = _
    rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [hr, joined, joined, inner_joinSpin, Bridge.Graph.weaken]
  change _ = _ + g.coupling e * discRadius (u (g.left e)) * discRadius (u (g.right e)) * _
  ring

omit [Fintype I] [Fintype E] in
theorem continuous_planar (f : Poly I) : Continuous fun w : I → ℂ => planar w f := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa [planar] using continuous_const
  | add f h hf hh => simp only [map_add]; exact hf.add hh
  | mul_X f x hf =>
    simp only [map_mul]
    refine hf.mul ?_
    rcases x with x | x
    · simpa [planar] using continuous_apply x
    · have hx : Continuous fun w : I → ℂ => conj (w x) :=
        Complex.continuous_conj.comp (continuous_apply x)
      simpa [planar] using hx

omit [Fintype E] in
theorem planar_monomial (q : I → ℝ) (z : I → Circle) (m : I ⊕ I →₀ ℕ) (c : ℝ≥0) :
    (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) (MvPolynomial.monomial m c)).re =
      c * (ratePower (Real.sqrt ∘ q) (fun x => m (Sum.inl x)) *
        ratePower (Real.sqrt ∘ q) (fun x => m (Sum.inr x)) *
        XY.re ((XY.Current.monomial XY.evaluation (fun x => m (Sum.inl x)) /
          XY.Current.monomial XY.evaluation (fun x => m (Sum.inr x))) z)) := by
  have hm (p : I → ℕ) : ((XY.Current.monomial XY.evaluation p z : Circle) : ℂ) =
      ∏ x, (z x : ℂ) ^ p x := by
    rw [XY.Current.monomial_apply]
    exact (map_prod Circle.coeHom (fun x => XY.evaluation x z ^ p x) Finset.univ).trans
      (Finset.prod_congr rfl fun _ _ => Circle.coe_pow _ _)
  have he : planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) (MvPolynomial.monomial m c) =
      ((c * (ratePower (Real.sqrt ∘ q) (fun x => m (Sum.inl x)) *
        ratePower (Real.sqrt ∘ q) (fun x => m (Sum.inr x))) : ℝ) : ℂ) *
        (((XY.Current.monomial XY.evaluation (fun x => m (Sum.inl x)) /
          XY.Current.monomial XY.evaluation (fun x => m (Sum.inr x))) z : Circle) : ℂ) := by
    change _ = _ * (((XY.Current.monomial XY.evaluation (fun x => m (Sum.inl x)) z) /
      (XY.Current.monomial XY.evaluation (fun x => m (Sum.inr x)) z) : Circle) : ℂ)
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, hm, hm, planar,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, map_mul, Complex.conj_ofReal, mul_pow,
      Finset.prod_mul_distrib, ratePower, Function.comp_apply, map_prod, map_pow]
    push_cast
    have hc : (algebraMap ℝ≥0 ℂ) c = ((c : ℝ) : ℂ) := rfl
    rw [hc]
    ring
  rw [he, Complex.re_ofReal_mul, XY.re, mul_assoc]

omit [Fintype I] in
theorem continuous_radius (i j : Fin N) : Continuous (radius (i := i) (j := j) (I := I)) :=
  continuous_pi fun x => continuous_const.sub
    ((continuous_subtypeVal.comp (continuous_apply x)).norm.pow 2)

theorem continuous_value (f : Poly I) : Continuous fun q => (value g f q).toReal := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have he (q : I → ℝ) : (value g (MvPolynomial.monomial m c) q).toReal =
        c * Sector.tagged g q (fun x => m (Sum.inl x)) (fun x => m (Sum.inr x)) := by
      rw [value_monomial]
      change ((c : ℝ≥0∞) * atom g m q).toReal = _
      rw [ENNReal.toReal_mul, atom, ENNReal.toReal_ofReal (Sector.tagged_nonneg g q _ _),
        ENNReal.coe_toReal]
    simp only [he]
    exact continuous_const.mul (Sector.continuous_tagged g _ _)
  | add f h hf hh =>
    simp only [map_add, Pi.add_apply, fun q => ENNReal.toReal_add (value_ne_top g f q)
      (value_ne_top g h q)]
    exact hf.add hh

/-- The phase integral of a polynomial is its planar table. -/
theorem integral_planar (q : I → ℝ) (f : Poly I) :
    (∫ z, (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) f).re *
      XY.angleWeight g.charge (g.weaken q) 1 z ∂XY.product I) = (value g f q).toReal := by
  have hc (f : Poly I) : Continuous fun z : I → Circle =>
      (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) f).re *
        XY.angleWeight g.charge (g.weaken q) 1 z :=
    (Complex.continuous_re.comp ((continuous_planar f).comp (continuous_pi fun x =>
      continuous_const.mul (continuous_subtypeVal.comp (continuous_apply x))))).mul
      (XY.continuous_angleWeight _ _ _)
  have hi (f : Poly I) := (hc f).integrable_of_hasCompactSupport (μ := XY.product I)
    (.of_compactSpace _)
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [planar_monomial, mul_assoc]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, value_monomial]
    change _ = ((c : ℝ≥0∞) * atom g m q).toReal
    rw [ENNReal.toReal_mul, atom, ENNReal.toReal_ofReal (Sector.tagged_nonneg g q _ _),
      Sector.tagged, ENNReal.coe_toReal, mul_assoc]
    rfl
  | add f h hf hh =>
    have he (z : I → Circle) :
        (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) (f + h)).re *
          XY.angleWeight g.charge (g.weaken q) 1 z =
        (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) f).re *
          XY.angleWeight g.charge (g.weaken q) 1 z +
        (planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) h).re *
          XY.angleWeight g.charge (g.weaken q) 1 z := by
      rw [map_add, Complex.add_re, add_mul]
    simp only [he]
    rw [integral_add (hi f) (hi h), hf, hh, map_add, Pi.add_apply,
      ENNReal.toReal_add (value_ne_top g f q) (value_ne_top g h q)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
