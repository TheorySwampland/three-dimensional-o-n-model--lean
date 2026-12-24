module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.Ring

/-! The signs in a box with arbitrary exterior signs as the finite Ising model
of the marked paths. The exterior signs act through the field at the inner
sites. This is the only place where Boolean signs are compared with units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open FixedCenter.Large.Wick (signed)

variable {β s : ℝ} {Λ : Finset Site} {a : Site → ℝ} {τ : Site → Bool}

/-- Boolean signs as units. -/
def unitEquiv : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem coe_unitEquiv (b : Bool) : ((unitEquiv b : ℤ) : ℝ) = sign b := by
  cases b <;> simp [unitEquiv, sign]

theorem sign_unitEquiv_symm (u : ℤˣ) : sign (unitEquiv.symm u) = ((u : ℤ) : ℝ) := by
  rw [← coe_unitEquiv, Equiv.apply_symm_apply]

/-- The signed coordinates of a configuration of signs. -/
def tinted (ω : Site → Bool) (a : Site → ℝ) (x : Site) : ℝ := sign (ω x) * a x

/-- The couplings inside a region. -/
def inner (β : ℝ) (Λ : Finset Site) (i j : ↥Λ) : ℝ := coupling β i.val j.val

/-- The fields at the inner sites. -/
def outer (β s : ℝ) (Λ : Finset Site) (ξ : Site → ℝ) (i : ↥Λ) : ℝ := exteriorField β s Λ ξ i.val

/-- The coordinates in a region. -/
def within (Λ : Finset Site) (ξ : Site → ℝ) (i : ↥Λ) : ℝ := ξ i.val

theorem inner_symm (β : ℝ) (Λ : Finset Site) (i j : ↥Λ) : inner β Λ i j = inner β Λ j i :=
  coupling_symm _ _ _

theorem inner_nonneg (hβ : 0 ≤ β) (i j : ↥Λ) : 0 ≤ inner β Λ i j := coupling_nonneg hβ _ _

theorem inner_self (β : ℝ) (i : ↥Λ) : inner β Λ i i = 0 :=
  ite_eq_right (Directional.not_adjacent i.val)

theorem boxKernel_in (β s : ℝ) (ξ : Site → ℝ) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    boxKernel β s Λ ξ x y =
      Mark.kernel (inner β Λ) (outer β s Λ ξ) (within Λ ξ) ⟨x, hx⟩ ⟨y, hy⟩ := dite_eq_left ⟨hx, hy⟩

theorem boxKernel_out (β s : ℝ) (ξ : Site → ℝ) {x y : Site} (h : ¬(x ∈ Λ ∧ y ∈ Λ)) :
    boxKernel β s Λ ξ x y = 0 := dite_eq_right h

/-- The energy of a region in signed coordinates. -/
theorem energy_eq (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (ω : Site → Bool) :
    Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a) ω =
      FixedCenter.Large.Wick.energy (inner β Λ) (within Λ (tinted ω a)) +
        ∑ i, outer β s Λ (tinted ω a) i * within Λ (tinted ω a) i := by
  let ψ := tinted ω a
  have h1 : ∑ e ∈ incidentBonds Λ, Frozen.bond β a e * (sign (ω e.1) * sign (ω (target e))) =
      ∑ e ∈ incidentBonds Λ, β * (ψ e.1 * ψ (target e)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Frozen.bond, ψ, tinted]
    ring
  have h2 : ∑ x ∈ Λ, Frozen.site s a x * sign (ω x) = ∑ x ∈ Λ, s * ψ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Frozen.site, ψ, tinted]
    ring
  have h3 (x : Site) : ∑ y : ↥Λ, coupling β x y.val * (ψ x * ψ y.val) =
      ∑ y ∈ adjacent x with y ∈ Λ, β * (ψ x * ψ y) := by
    rw [sum_coupling β Λ x fun y => ψ x * ψ y, Finset.mul_sum]
  rw [Frozen.energy, h1, h2, sum_incident Λ (g := fun x y => β * (ψ x * ψ y)) fun x y => by ring,
    FixedCenter.Large.Wick.energy, add_assoc]
  change _ = (∑ x : ↥Λ, ∑ y : ↥Λ, coupling β x.val y.val * (ψ x.val * ψ y.val)) / 2 +
    ∑ x : ↥Λ, exteriorField β s Λ ψ x.val * ψ x.val
  simp only [h3]
  rw [Finset.sum_coe_sort Λ fun x => ∑ y ∈ adjacent x with y ∈ Λ, β * (ψ x * ψ y),
    Finset.sum_coe_sort Λ fun x => exteriorField β s Λ ψ x * ψ x, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [exteriorField, add_mul, Finset.sum_mul, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)

theorem outer_merge (β s : ℝ) (a : Site → ℝ) (τ : Site → Bool) (b : ↥Λ → Bool) :
    outer β s Λ (tinted (Frozen.merge τ b) a) = outer β s Λ (tinted τ a) := by
  funext i
  refine congrArg (s + ·) (Finset.sum_congr rfl fun y hy => ?_)
  rw [tinted, Frozen.merge_out _ _ (Finset.mem_sdiff.mp hy).2, tinted]

theorem within_merge (a : Site → ℝ) (τ : Site → Bool) (b : ↥Λ → Bool) :
    within Λ (tinted (Frozen.merge τ b) a) = signed (fun i => unitEquiv (b i)) (within Λ a) := by
  funext i
  rw [within, tinted, Frozen.merge_in _ _ i.property, signed, coe_unitEquiv]
  rfl

/-- The signs of an interior assignment of units. -/
def filled (τ : Site → Bool) (u : ↥Λ → ℤˣ) : Site → Bool :=
  Frozen.merge τ fun i => unitEquiv.symm (u i)

/-- The conditional expectation of the signs in a region is an Ising mean. -/
theorem sample_eq (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (τ : Site → Bool)
    (F : (Site → Bool) → ℝ) :
    Frozen.sample Λ (Frozen.bond β a) (Frozen.site s a) τ F =
      Mark.signMean (inner β Λ) (outer β s Λ (tinted τ a)) (fun u => F (filled τ u))
        (within Λ a) := by
  have h (G : (Site → Bool) → ℝ) :
      ∑ b : ↥Λ → Bool, G (Frozen.merge τ b) * Real.exp (Frozen.energy Λ (Frozen.bond β a)
        (Frozen.site s a) (Frozen.merge τ b)) =
      ∑ u : ↥Λ → ℤˣ, G (filled τ u) * Real.exp (FixedCenter.Large.Wick.energy (inner β Λ)
        (signed u (within Λ a)) + ∑ i, outer β s Λ (tinted τ a) i * signed u (within Λ a) i) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (.refl _) unitEquiv) _ _ fun b => ?_
    have hb : filled τ (Equiv.arrowCongr (.refl _) unitEquiv b) = Frozen.merge τ b := by
      refine congrArg (Frozen.merge τ) (funext fun i => ?_)
      exact unitEquiv.symm_apply_apply (b i)
    rw [hb, energy_eq, outer_merge, within_merge]
    rfl
  have h1 := h fun _ => 1
  simp only [one_mul] at h1
  rw [Frozen.sample_eq, h, Frozen.partition, h1, Mark.signMean, Mark.mass, Mark.signSum,
    Mark.signSum, div_div_div_cancel_right₀ (by positivity)]
  simp only [one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
