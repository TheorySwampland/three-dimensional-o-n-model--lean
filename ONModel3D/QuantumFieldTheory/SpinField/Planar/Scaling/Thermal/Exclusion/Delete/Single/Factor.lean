module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Group

/-! The two open-bond likelihoods multiplied into the original energy.
For a reported closed bond the dependence on the product of transverse
spins becomes an even function, for any nonnegative bond strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {A U V S : Finset Site} {w : BondState A}
  {σ τ : SpinConfiguration 2} {i : Fin 2} {z : Site} {q : Site → Site}

def value (σ : SpinConfiguration 2) (i : Fin 2) (e : LatticeBond) : ℝ :=
  (σ e.1).val i * (σ (target e)).val i

def factor (b : Bool) (J u : ℝ) : ℝ :=
  (if b then 1 - Real.exp (-(2 * J * max u 0)) else Real.exp (-(2 * J * max u 0))) *
    Real.exp (J * u)

theorem closed (J u : ℝ) : factor false J u = Real.exp (-(J * |u|)) := by
  change Real.exp _ * _ = _
  rw [← Real.exp_add]
  apply congrArg Real.exp
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, abs_of_nonneg hu]
    ring
  · rw [max_eq_right hu, abs_of_nonpos hu]
    ring

def energy (J : LatticeBond → ℝ) (σ : SpinConfiguration 2) (e : LatticeBond) : ℝ :=
  ∏ i, Real.exp (J e * value σ i e)

def weight (J : LatticeBond → ℝ) (A : Finset Site) (σ : SpinConfiguration 2) : ℝ :=
  ∏ e ∈ internalBonds A, energy J σ e

theorem product (J : LatticeBond → ℝ) (w : BondState A) (σ : SpinConfiguration 2) :
    likelihood J w σ * weight J A σ =
      ∏ i, ∏ e, factor (w i e) (J e.val) (value σ i e.val) := by
  unfold weight energy
  rw [← Finset.prod_coe_sort, Finset.prod_comm
    (f := fun e : ↥(internalBonds A) => fun i => Real.exp (J e.val * value σ i e.val)),
    likelihood, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [factor, Bond.opening, value, sub_sub_cancel]

/-- Only one component is reflected. The sign change can depend on
the site. -/
def Reflection (S : Finset Site) (i : Fin 2) (r : Site → Bool)
    (σ τ : SpinConfiguration 2) : Prop :=
  ∀ x ∈ S, ∀ j : Fin 2, (τ x).val j = (σ x).val j * (if j = i then sign (r x) else 1)

variable {r : Site → Bool} {e : LatticeBond}

theorem Reflection.value_eq (h : Reflection S i r σ τ)
    (he : e ∈ internalBonds S) (j : Fin 2) (hr : j = i → r e.1 = r (target e)) :
    value τ j e = value σ j e := by
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  rw [value, h _ hx, h _ hy, value]
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj, hr hj]
    cases r (target e) <;> simp [sign]
  · simp [hj]

theorem Reflection.value_abs (h : Reflection S i r σ τ)
    (he : e ∈ internalBonds S) (j : Fin 2) : |value τ j e| = |value σ j e| := by
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  have hs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  rw [value, h _ hx, h _ hy, value]
  by_cases hj : j = i <;> simp [hj, abs_mul, hs]

/-- Cancellation on the recorded bonds only. The couplings at the
two ends of an edge are the ones in the actual perturbed graph. -/
theorem Grouping.cancel (h : Grouping w i U V q z) (ha : A ⊆ S)
    (hf : Reflection S i (r ∘ q) σ τ) (J : LatticeBond → ℝ) :
    likelihood J w τ * weight J A τ = likelihood J w σ * weight J A σ := by
  rw [product, product]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun e _ => ?_
  have he := XY.Current.internal_mono ha e.property
  cases hb : w j e
  · rw [closed, closed, hf.value_abs he]
  · refine congrArg (factor true (J e.val)) (hf.value_eq he j ?_)
    intro hji
    subst j
    obtain ⟨hx,hy⟩ := mem_internal.mp e.property
    exact congrArg r (h.linked _ hx _ hy (.rel _ _ ⟨e,hb,rfl,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
