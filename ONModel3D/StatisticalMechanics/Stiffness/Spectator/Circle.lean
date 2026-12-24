module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Directed
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Undirected
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Character
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local

/-! The integral over the angles of one plane, with an imaginary rotation on every
edge, is a gas of loops. The field is an edge to an additional site whose angle
is fixed, and every loop carries the exponential of its flow -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal ComplexConjugate
open MeasureTheory PhaseDiagram FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E]

/-- The first endpoint of an edge or of a field line. -/
def head (u : E → I) : E ⊕ I → Option I := Sum.elim (fun e => some (u e)) some

/-- The second endpoint of an edge or of a field line. -/
def tail (v : E → I) : E ⊕ I → Option I := Sum.elim (fun e => some (v e)) fun _ => none

/-- The angles, with the fixed angle of the additional site. -/
def point (x : I → Circle) (o : Option I) : ℂ := o.elim 1 fun i => (x i : ℂ)

/-- The monomials in the coordinates of the plane and their conjugates. -/
def mono (r : Option I → ℝ) (p : (Option I → ℕ) × (Option I → ℕ)) (x : I → Circle) : ℂ :=
  ∏ o, ((r o : ℂ) * point x o) ^ p.1 o * ((r o : ℂ) * conj (point x o)) ^ p.2 o

/-- The sign of the rotation along an orientation. -/
def orient {K : Type*} (a : K → ℝ) (d : K × Bool) : ℝ := if d.2 then -a d.1 else a d.1

open scoped Classical in
/-- The integrals of the monomials. -/
def monoValue (r : Option I → ℝ) (p : (Option I → ℕ) × (Option I → ℕ)) : ℝ :=
  if ∀ i, p.1 (some i) = p.2 (some i) then ∏ o, r o ^ (p.1 o + p.2 o) else 0

omit [Fintype I] in
theorem continuous_point (o : Option I) : Continuous fun x : I → Circle => point x o := by
  cases o with
  | none => exact continuous_const
  | some i => exact continuous_subtypeVal.comp (continuous_apply i)

omit [Fintype I] in
theorem norm_point (x : I → Circle) (o : Option I) : ‖point x o‖ = 1 := by
  cases o <;> simp [point]

theorem continuous_mono (r : Option I → ℝ) (p : (Option I → ℕ) × (Option I → ℕ)) :
    Continuous (mono r p) :=
  continuous_finsetProd _ fun o _ => ((continuous_const.mul (continuous_point o)).pow _).mul
    ((continuous_const.mul (Complex.continuous_conj.comp (continuous_point o))).pow _)

theorem mono_add (r : Option I → ℝ) (p q : (Option I → ℕ) × (Option I → ℕ)) (x : I → Circle) :
    mono r (p + q) x = mono r p x * mono r q x := by
  simp only [mono, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun o _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem norm_mono_le {r : Option I → ℝ} (h0 : ∀ o, 0 ≤ r o) (h1 : ∀ o, r o ≤ 1)
    (p : (Option I → ℕ) × (Option I → ℕ)) (x : I → Circle) : ‖mono r p x‖ ≤ 1 := by
  rw [mono, norm_prod]
  refine Finset.prod_le_one₀ (fun o _ => norm_nonneg _) fun o _ => ?_
  rw [norm_mul, norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_conj, norm_point,
    Complex.norm_real, Real.norm_of_nonneg (h0 o), mul_one]
  exact (mul_le_of_le_one_left (pow_nonneg (h0 o) _) (pow_le_one₀ (h0 o) (h1 o))).trans
    (pow_le_one₀ (h0 o) (h1 o))

/-- An eigenfunction of one rotation with a nontrivial eigenvalue. -/
theorem integral_eigen {f : (I → Circle) → ℂ} {y : I → Circle} {c : ℂ} (hc : c ≠ 1)
    (h : ∀ x, f (y * x) = c * f x) : ∫ x, f x ∂XY.product I = 0 := by
  have h1 := integral_mul_left_eq_self (μ := XY.product I) f y
  simp only [h, integral_const_mul] at h1
  have h2 : (c - 1) * ∫ x, f x ∂XY.product I = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc)

theorem integral_mono_value [DecidableEq I] (r : Option I → ℝ)
    (p : (Option I → ℕ) × (Option I → ℕ)) :
    ∫ x, mono r p x ∂XY.product I = (monoValue r p : ℂ) := by
  have hn (x : I → Circle) (o : Option I) : point x o * conj (point x o) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_point]
    simp
  by_cases h : ∀ i, p.1 (some i) = p.2 (some i)
  · have hm (x : I → Circle) : mono r p x = (monoValue r p : ℂ) := by
      rw [monoValue, ite_eq_left h, mono]
      push_cast
      refine Finset.prod_congr rfl fun o _ => ?_
      cases o with
      | none => simp [point, pow_add]
      | some i =>
        rw [mul_pow, mul_pow, h i, pow_add]
        calc
          _ = (r (some i) : ℂ) ^ p.2 (some i) * (r (some i) : ℂ) ^ p.2 (some i) *
              (point x (some i) * conj (point x (some i))) ^ p.2 (some i) := by
            rw [mul_pow]
            ring
          _ = _ := by rw [hn, one_pow, mul_one]
    simp [hm]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [monoValue, ite_eq_right h, Complex.ofReal_zero]
    let n : ℤ := (p.1 (some i) : ℤ) - p.2 (some i)
    have hn0 : n ≠ 0 := fun hz => hi (by omega)
    obtain ⟨z,hz⟩ : ∃ z : Circle, ((z ^ n : Circle) : ℂ) ≠ 1 := by
      refine ⟨Circle.exp (Real.pi / n),fun hz => ?_⟩
      have h1 : (Circle.exp (Real.pi / n)) ^ n = Circle.exp Real.pi := by
        rw [← Circle.exp_intCast_mul]
        congr 1
        field_simp
      rw [h1, Circle.coe_exp, Complex.exp_pi_mul_I] at hz
      norm_num at hz
    refine integral_eigen (y := Pi.mulSingle i z) hz fun x => ?_
    have hp (o : Option I) : ((r o : ℂ) * point (Pi.mulSingle i z * x) o) ^ p.1 o *
        ((r o : ℂ) * conj (point (Pi.mulSingle i z * x) o)) ^ p.2 o =
          (if o = some i then ((z ^ n : Circle) : ℂ) else 1) *
            (((r o : ℂ) * point x o) ^ p.1 o * ((r o : ℂ) * conj (point x o)) ^ p.2 o) := by
      cases o with
      | none => simp [point]
      | some k =>
        by_cases hk : k = i
        · subst hk
          have hv : ((z ^ n : Circle) : ℂ) = (z : ℂ) ^ p.1 (some k) * conj (z : ℂ) ^ p.2 (some k) := by
            rw [← Circle.coe_inv_eq_conj, zpow_sub, zpow_natCast, zpow_natCast]
            simp
          simp only [point, Option.elim, Pi.mul_apply, Pi.mulSingle_eq_same, Circle.coe_mul,
            map_mul, ite_true, hv]
          ring
        · simp [point, hk]
    simp only [mono, hp, Finset.prod_mul_distrib]
    simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
