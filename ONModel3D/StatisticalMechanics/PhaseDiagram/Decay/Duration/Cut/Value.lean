module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Planar tables at given remaining squared radii, as a linear functional of
polynomials with nonnegative coefficients in the positive and the negative labels.
The chain of one positive label ends at one of the negative labels, traceaxis/active.md
(4), which is a derivative of the polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open MvPolynomial (X pderiv)
open XY.Current (ratePower)

/-- Polynomials in the positive labels `Sum.inl x` and the negative labels `Sum.inr x`. -/
abbrev Poly (I : Type) := MvPolynomial (I ⊕ I) ℝ≥0

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F : Reading I}

omit [DecidableEq I] in
/-- The planar table of a monomial, before division by the partition function. -/
def atom (m : I ⊕ I →₀ ℕ) : Reading I :=
  fun q => ENNReal.ofReal (Sector.tagged g q (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)))

omit [DecidableEq I] in
/-- The planar table of a polynomial. -/
def value : Poly I →ₗ[ℝ≥0] Reading I :=
  (MvPolynomial.basisMonomials (I ⊕ I) ℝ≥0).constr ℝ≥0 (atom g)

omit [DecidableEq I] in
theorem value_monomial (m : I ⊕ I →₀ ℕ) (c : ℝ≥0) :
    value g (MvPolynomial.monomial m c) = c • atom g m := by
  have h : (MvPolynomial.monomial m c : Poly I) = c • MvPolynomial.basisMonomials (I ⊕ I) ℝ≥0 m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, value, Module.Basis.constr_basis]

omit [DecidableEq I] in
theorem measurable_atom (m : I ⊕ I →₀ ℕ) : Measurable (atom g m) :=
  (Sector.continuous_tagged g _ _).measurable.ennreal_ofReal

omit [DecidableEq I] in
theorem measurable_value (f : Poly I) : Measurable (value g f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c => rw [value_monomial]; exact (measurable_atom g m).const_smul c
  | add f h hf hh => rw [map_add]; exact hf.add hh

omit [DecidableEq I] in
theorem value_ne_top (f : Poly I) (q : I → ℝ) : value g f q ≠ ⊤ := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [value_monomial]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  | add f h hf hh => rw [map_add]; exact ENNReal.add_ne_top.mpr ⟨hf, hh⟩

omit [DecidableEq I] in
theorem value_C (c : ℝ≥0) (f : Poly I) (q : I → ℝ) :
    value g (MvPolynomial.C c * f) q = c * value g f q := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul]; rfl

omit [DecidableEq I] in
theorem value_one (q : I → ℝ) : value g 1 q = Z g q := by
  have h : (1 : Poly I) = MvPolynomial.monomial 0 1 := rfl
  rw [h, value_monomial, one_smul]
  exact congrArg ENNReal.ofReal (Sector.tagged_zero g q)

/-- The operator of a chain as an integral over its paths. -/
theorem bare_eval (hF : Measurable F) (q : I → ℝ) (a b : I) :
    act (bare g a b) F q = ∫⁻ t, F (t 0) ∂Walk.paths g a b (initial q) := by
  rw [Walk.paths_eval g a b (initial q) (f := fun t => F (t 0))
    (hF.comp (measurable_pi_apply 0)), act, tsum_list]
  rw [bare, zero_mul, zero_add, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · refine tsum_congr fun w => ?_
    by_cases h : finish a w = b
    · subst h
      rw [ite_eq_left rfl]
      exact (congrArg (· * _) (by simp [bare])).trans (run_end g hF w a (initial q)).symm
    · simp [bare, h]
  · intro i _ hi
    simp [bare, hi]

theorem atom_pull (hq : 0 ≤ q) (v : I) (m : I ⊕ I →₀ ℕ) :
    atom g (m + Finsupp.single (Sum.inl v) 1) q =
      ∑ b, (m (Sum.inr b) : ℝ≥0∞) * act (bare g v b) (atom g (m - Finsupp.single (Sum.inr b) 1)) q := by
  have hp : (fun i => (m + Finsupp.single (Sum.inl v) 1 : I ⊕ I →₀ ℕ) (Sum.inl i)) =
      (fun i => m (Sum.inl i)) + Pi.single v 1 := by
    funext i
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hn : (fun i => (m + Finsupp.single (Sum.inl v) 1 : I ⊕ I →₀ ℕ) (Sum.inr i)) = fun i => m (Sum.inr i) := by
    funext i
    simp
  rw [atom, hp, hn, ← read_tagged g hq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (fun i => (m - Finsupp.single (Sum.inr b) 1 : I ⊕ I →₀ ℕ) (Sum.inl i)) = fun i => m (Sum.inl i) := by
    funext i
    simp
  have hc : (fun i => (m - Finsupp.single (Sum.inr b) 1 : I ⊕ I →₀ ℕ) (Sum.inr i)) =
      (fun i => m (Sum.inr i)) - Pi.single b 1 := by
    funext i
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [bare_eval g (measurable_atom g _), ← lintegral_const_mul _
    (f := fun t : History I => atom g (m - Finsupp.single (Sum.inr b) 1) (t 0))
    ((measurable_atom g _).comp (measurable_pi_apply 0))]
  refine lintegral_congr fun t => ?_
  rw [atom, hb, hc, Sector.terminal, Sector.tagged_eq, mul_left_comm,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The first positive label is joined to one of the negative labels. -/
theorem pull (hq : 0 ≤ q) (v : I) (f : Poly I) :
    value g (X (Sum.inl v) * f) q =
      ∑ b, act (bare g v b) (value g (pderiv (Sum.inr b) f)) q := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hx : (X (Sum.inl v) * MvPolynomial.monomial m c : Poly I) =
        MvPolynomial.monomial (m + Finsupp.single (Sum.inl v) 1) c := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hx, value_monomial]
    change (c : ℝ≥0∞) * _ = _
    rw [atom_pull g hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.pderiv_monomial, value_monomial, ← mul_assoc]
    have hs : (((c * (m (Sum.inr b) : ℝ≥0)) : ℝ≥0) • atom g (m - Finsupp.single (Sum.inr b) 1)) =
        fun s => ((c : ℝ≥0∞) * (m (Sum.inr b) : ℝ≥0∞)) *
          atom g (m - Finsupp.single (Sum.inr b) 1) s := by
      funext s
      change ((c * (m (Sum.inr b) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * _ = _
      push_cast
      rfl
    rw [hs, act_scale _ (measurable_atom g _)]
  | add f h hf hh =>
    have hs (b : I) : act (bare g v b) (value g (pderiv (Sum.inr b) (f + h))) q =
        act (bare g v b) (value g (pderiv (Sum.inr b) f)) q +
          act (bare g v b) (value g (pderiv (Sum.inr b) h)) q := by
      rw [map_add, map_add, ← act_add _ (measurable_value g _)]
      rfl
    rw [mul_add, map_add, Pi.add_apply, hf, hh, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (hs b).symm

/-- One chain between a positive and a negative label is one part of the table. -/
theorem lower (hq : 0 ≤ q) (v b : I) (f : Poly I) :
    act (bare g v b) (value g f) q ≤ value g (X (Sum.inl v) * (X (Sum.inr b) * f)) q := by
  rw [pull g hq]
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => zero_le) (Finset.mem_univ b))
  have hd : pderiv (Sum.inr b) (X (Sum.inr b) * f : Poly I) = f + X (Sum.inr b) * pderiv (Sum.inr b) f := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  refine Marks.below _ hq fun s _ _ => ?_
  rw [hd, map_add]
  exact le_self_add

/-- Opposite labels at one site give the remaining squared radius. -/
theorem value_square (hq : 0 ≤ q) (x : I) (f : Poly I) :
    value g (X (Sum.inl x) * (X (Sum.inr x) * f)) q = ENNReal.ofReal (q x) * value g f q := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hx : (X (Sum.inl x) * (X (Sum.inr x) * MvPolynomial.monomial m c) : Poly I) =
        MvPolynomial.monomial (m + Finsupp.single (Sum.inr x) 1 + Finsupp.single (Sum.inl x) 1) c := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      abel
    have hp : (fun i => (m + Finsupp.single (Sum.inr x) 1 + Finsupp.single (Sum.inl x) 1 : I ⊕ I →₀ ℕ) (Sum.inl i)) =
        (fun i => m (Sum.inl i)) + Pi.single x 1 := by
      funext i
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hn : (fun i => (m + Finsupp.single (Sum.inr x) 1 + Finsupp.single (Sum.inl x) 1 : I ⊕ I →₀ ℕ) (Sum.inr i)) =
        (fun i => m (Sum.inr i)) + Pi.single x 1 := by
      funext i
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have ht : Sector.tagged g q ((fun i => m (Sum.inl i)) + Pi.single x 1)
        ((fun i => m (Sum.inr i)) + Pi.single x 1) =
        q x * Sector.tagged g q (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)) := by
      simp only [Sector.tagged, Sector.ratePower_add, XY.Current.monomial_mul,
        XY.Current.ratePower_single, Function.comp_apply, mul_div_mul_right_eq_div]
      linear_combination (ratePower (Real.sqrt ∘ q) (fun i => m (Sum.inl i)) *
        ratePower (Real.sqrt ∘ q) (fun i => m (Sum.inr i)) *
        XY.coefficient g.charge (g.weaken q) (XY.Current.monomial XY.evaluation (fun i => m (Sum.inl i)) /
          XY.Current.monomial XY.evaluation (fun i => m (Sum.inr i)))) * Real.mul_self_sqrt (hq x)
    rw [hx, value_monomial, value_monomial]
    change (c : ℝ≥0∞) * _ = _ * ((c : ℝ≥0∞) * _)
    rw [atom, hp, hn, ht, ENNReal.ofReal_mul (hq x), mul_left_comm]
    rfl
  | add f h hf hh => simp only [mul_add, map_add, Pi.add_apply, hf, hh]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
