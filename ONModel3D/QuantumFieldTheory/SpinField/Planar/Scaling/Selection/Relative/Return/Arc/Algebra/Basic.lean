module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action
import Mathlib.Tactic.Ring

/-! The finite jet Euler operator obeys Leibniz, so the common
stationary response is preserved by algebra operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated.Arc

open MvPowerSeries Measured Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet realForm)

variable {ι : Type} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℝ R]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ}

theorem euler_mul (u v : Jet ℂ n) :
    euler n (u*v) = u * euler n v + v * euler n u := by
  obtain ⟨x,rfl⟩ := reduction_surjective n u
  obtain ⟨y,rfl⟩ := reduction_surjective n v
  calc
    _ = reduction n (Selection.Linear.E (x*y)) := by rw [← (reduction n).map_mul,euler_apply]
    _ = _ := by
      simp only [euler_apply,Selection.Linear.E_apply,Derivation.leibniz,smul_eq_mul,mul_add,map_add,map_mul]
      ring

theorem euler_real (a : ℝ) : euler n (algebraMap ℝ (Jet ℂ n) a) = 0 := by
  let c := algebraMap ℝ ℂ a
  have hc : reduction n (PowerSeries.C c) = algebraMap ℂ (Jet ℂ n) c := by
    rw [reduction_apply,PowerSeries.trunc_C,Jet.mk_C]
  rw [IsScalarTower.algebraMap_apply ℝ ℂ,← hc,euler_apply,Selection.Linear.E_apply,
    PowerSeries.derivative_C,mul_zero,map_zero]

variable (D : ι → Derivation ℝ R R) (p : R →ₐ[ℝ] Quotient F M)

def jetMap (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) : R →ₐ[ℝ] Jet ℂ n :=
  ((realForm n).val.comp (evaluate hn ψ)).comp p

omit [Fintype ι] in
@[simp] theorem jetMap_apply (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (x : R) :
    jetMap p hn ψ x = along hn ψ (p x) := rfl

def velocity (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (x : R) : Jet ℂ n :=
  ∑ i, jetMap p hn ψ (D i x) * speed ψ i

/-- An operation obeys the chain rule on every stationary arc. -/
def Rule (x : R) : Prop :=
  ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
    euler n (along hn ψ (p x)) = ∑ i, along hn ψ (p (D i x)) * speed ψ i

private theorem velocity_add (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (x y : R) :
    velocity D p hn ψ (x+y) = velocity D p hn ψ x + velocity D p hn ψ y := by
  simp only [velocity,map_add,add_mul,Finset.sum_add_distrib]

private theorem velocity_mul (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (x y : R) :
    velocity D p hn ψ (x*y) =
      jetMap p hn ψ x * velocity D p hn ψ y + jetMap p hn ψ y * velocity D p hn ψ x := by
  simp only [velocity,Derivation.leibniz,smul_eq_mul,map_add,map_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rule_add {x y : R} (hx : Rule D p x) (hy : Rule D p y) : Rule D p (x+y) := by
  intro n hn ψ
  change Scalar.E n (jetMap p hn ψ (x+y)) = velocity D p hn ψ (x+y)
  rw [velocity_add,map_add,map_add]
  exact congrArg₂ (· + ·) (hx n hn ψ) (hy n hn ψ)

theorem rule_mul {x y : R} (hx : Rule D p x) (hy : Rule D p y) : Rule D p (x*y) := by
  intro n hn ψ
  change euler n (jetMap p hn ψ (x*y)) = velocity D p hn ψ (x*y)
  rw [velocity_mul,map_mul,euler_mul]
  exact congrArg₂ (· + ·) (congrArg (jetMap p hn ψ x * ·) (hy n hn ψ))
    (congrArg (jetMap p hn ψ y * ·) (hx n hn ψ))

theorem rule_real (a : ℝ) : Rule D p (algebraMap ℝ R a) := by
  intro n hn ψ
  change euler n (jetMap p hn ψ (algebraMap ℝ R a)) = velocity D p hn ψ (algebraMap ℝ R a)
  rw [AlgHom.commutes,euler_real]
  simp only [velocity,Derivation.map_algebraMap,map_zero,zero_mul,Finset.sum_const_zero]

/-- The subalgebra of all operations that obey the common Euler rule. -/
def algebra : Subalgebra ℝ R where
  carrier := {x | Rule D p x}
  mul_mem' := rule_mul D p
  add_mem' := rule_add D p
  algebraMap_mem' := rule_real D p

@[simp] theorem mem_algebra {x : R} : x ∈ algebra D p ↔ Rule D p x := Iff.rfl

theorem rule_sum {κ : Type*} (s : Finset κ) (g : κ → R)
    (h : ∀ i ∈ s, Rule D p (g i)) : Rule D p (∑ i ∈ s, g i) :=
  (algebra D p).sum_mem h

theorem rule_prod {κ : Type*} (s : Finset κ) (g : κ → R)
    (h : ∀ i ∈ s, Rule D p (g i)) : Rule D p (∏ i ∈ s, g i) :=
  (algebra D p).prod_mem h

/-- A unit factor can be cancelled in the Euler identity. -/
theorem of_mul {x y : R} (hx : Rule D p x) (hxy : Rule D p (x*y)) (hu : IsUnit x) : Rule D p y := by
  intro n hn ψ
  let f := jetMap p hn ψ
  have he : euler n (f x) = velocity D p hn ψ x := hx n hn ψ
  have hp : euler n (f (x*y)) = velocity D p hn ψ (x*y) := hxy n hn ψ
  change euler n (f y) = velocity D p hn ψ y
  have hu' : IsUnit (f x) := hu.map f.toMonoidHom
  apply hu'.mul_left_cancel
  have h : f x * euler n (f y) + f y * euler n (f x) =
      f x * velocity D p hn ψ y + f y * velocity D p hn ψ x := calc
    _ = euler n (f (x*y)) := by rw [map_mul,euler_mul]
    _ = _ := hp.trans (velocity_mul D p hn ψ x y)
  rw [he] at h
  exact add_right_cancel h

theorem unit_inv (u : Rˣ) (hu : Rule D p (↑u : R)) : Rule D p (↑(u⁻¹) : R) := by
  apply of_mul D p hu _ u.isUnit
  simpa only [Units.mul_inv,mem_algebra] using (algebra D p).one_mem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated.Arc
end
