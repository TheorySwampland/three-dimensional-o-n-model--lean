module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Definition
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Commuting operators on functions of the charges and the radii. One operator
integrates a radius over smaller values, the other moves a charge. Polynomials
in these operators act without any order of the factors,
uniform-phase-diagram/arm/diagonal.md, lines 36–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type}

/-- Functions of an integer charge and continuous functions of the radii. -/
abbrev Field (V : Type) := (V → ℤ) → C(V → ℝ, ℝ)

/-- Add a fixed charge. -/
def shift (e : V → ℤ) : Module.End ℝ (Field V) where
  toFun F r := F (r + e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq V]

theorem continuous_shrink (x : V) (f : C(V → ℝ, ℝ)) :
    Continuous fun R : V → ℝ => ∫ s in (0 : ℝ)..R x, s * f (update R x s) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (R : V → ℝ) s => s * f (update R x s)) ?_ (continuous_apply x)
  exact continuous_snd.mul (f.continuous.comp (continuous_fst.update x continuous_snd))

theorem continuous_line (x : V) (f : C(V → ℝ, ℝ)) (R : V → ℝ) :
    Continuous fun s : ℝ => s * f (update R x s) :=
  continuous_id.mul (f.continuous.comp (continuous_const.update x continuous_id))

/-- Integrate one radius over all smaller values with the weight `s ds`. -/
def shrink (x : V) : Module.End ℝ (Field V) where
  toFun F r := ⟨fun R => ∫ s in (0 : ℝ)..R x, s * F r (update R x s), continuous_shrink x (F r)⟩
  map_add' F G := by
    funext r
    ext R
    change ∫ s in (0 : ℝ)..R x, s * (F r (update R x s) + G r (update R x s)) =
      (∫ s in (0 : ℝ)..R x, s * F r (update R x s)) + ∫ s in (0 : ℝ)..R x, s * G r (update R x s)
    rw [← intervalIntegral.integral_add ((continuous_line x (F r) R).intervalIntegrable _ _)
      ((continuous_line x (G r) R).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => mul_add _ _ _
  map_smul' c F := by
    funext r
    ext R
    change ∫ s in (0 : ℝ)..R x, s * (c * F r (update R x s)) =
      c * ∫ s in (0 : ℝ)..R x, s * F r (update R x s)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => mul_left_comm _ _ _

theorem shrink_apply (x : V) (F : Field V) (r : V → ℤ) (R : V → ℝ) :
    shrink x F r R = ∫ s in (0 : ℝ)..R x, s * F r (update R x s) := rfl

omit [DecidableEq V] in
theorem shift_apply (e : V → ℤ) (F : Field V) (r : V → ℤ) : shift e F r = F (r + e) := rfl

theorem shrink_comm (x y : V) : Commute (shrink x) (shrink y) := by
  by_cases h : x = y
  · rw [h]
  refine LinearMap.ext fun F => funext fun r => ContinuousMap.ext fun R => ?_
  change ∫ s in (0 : ℝ)..R x, s * (∫ t in (0 : ℝ)..update R x s y,
      t * F r (update (update R x s) y t)) =
    ∫ t in (0 : ℝ)..R y, t * (∫ s in (0 : ℝ)..update R y t x, s * F r (update (update R y t) x s))
  simp only [update_of_ne (Ne.symm h), update_of_ne h, ← intervalIntegral.integral_const_mul]
  have hu : Continuous fun p : ℝ × ℝ => update (update R x p.1) y p.2 :=
    Continuous.update (Continuous.update (continuous_const (y := R)) x continuous_fst) y
      continuous_snd
  have hc : Continuous fun p : ℝ × ℝ => p.1 * (p.2 * F r (update (update R x p.1) y p.2)) :=
    continuous_fst.mul (continuous_snd.mul ((F r).continuous.comp hu))
  have hi : IntegrableOn (uncurry fun s t : ℝ => s * (t * F r (update (update R x s) y t)))
      (Set.uIoc 0 (R x) ×ˢ Set.uIoc 0 (R y)) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * (p.2 * F r (update (update R x p.1) y p.2)))
        (Set.uIcc 0 (R x) ×ˢ Set.uIcc 0 (R y)) :=
      hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    exact h1.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hi]
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun s _ => ?_
  rw [update_comm h, mul_left_comm]

omit [DecidableEq V] in
theorem shift_comm (d e : V → ℤ) : Commute (shift d) (shift e) :=
  LinearMap.ext fun F => funext fun r => by
    change F (r + d + e) = F (r + e + d)
    rw [add_right_comm]

theorem shrink_shift (x : V) (e : V → ℤ) : Commute (shrink x) (shift e) := rfl

/-- The generators: a radius integral for each site and a move for each ordered pair. -/
def generator : V ⊕ (V × V) → Module.End ℝ (Field V)
  | .inl x => shrink x
  | .inr p => shift (hop p.1 p.2)

theorem generator_comm (i j : V ⊕ (V × V)) : Commute (generator i) (generator j) := by
  rcases i with x | p <;> rcases j with y | q
  · exact shrink_comm x y
  · exact shrink_shift x _
  · exact (shrink_shift y _).symm
  · exact shift_comm _ _

/-- Polynomials in the operators. -/
abbrev Word (V : Type) := MvPolynomial (V ⊕ (V × V)) ℝ

open scoped IsMulCommutative in
/-- The action of polynomials. -/
def act : Word V →ₐ[ℝ] Module.End ℝ (Field V) :=
  haveI : IsMulCommutative (Algebra.adjoin ℝ (Set.range (generator (V := V)))) :=
    Algebra.isMulCommutative_adjoin ℝ (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact generator_comm i j)
  (Algebra.adjoin ℝ (Set.range (generator (V := V)))).val.comp
    (MvPolynomial.aeval fun i => ⟨generator i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

theorem act_X (i : V ⊕ (V × V)) : act (MvPolynomial.X i) = generator i := by
  simp only [act, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

/-- The radius integral as a polynomial. -/
def rad (x : V) : Word V := MvPolynomial.X (.inl x)

/-- The sum of no move and one move as a polynomial. -/
def move (x y : V) : Word V := 1 + MvPolynomial.X (.inr (x, y))

theorem act_rad (x : V) (F : Field V) : act (rad x) F = shrink x F := by
  rw [rad, act_X]
  rfl

theorem act_move (x y : V) (F : Field V) (r : V → ℤ) :
    act (move x y) F r = F r + F (r + hop x y) := by
  rw [move, map_add, map_one, act_X]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
