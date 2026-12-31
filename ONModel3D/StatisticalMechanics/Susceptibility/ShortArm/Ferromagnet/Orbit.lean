module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Sign
import Mathlib.Tactic

/-! Separating the internal bonds and the auxiliary signs along an orbit of the empty-axis flips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet

open LeeYang
open ExternalField (Profile)
open ExternalField.Decay (Internal tail head)
open FixedCenter.Large
open FixedCenter.Large.Sign (flip_hidden)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {Λ : Finset Site}

variable {K : Type} [Fintype K] {w : Profile N} {J : K → ↥Λ → ℝ}

def axialBond (β : ℝ) (a : Fin N) (σ : Pattern N Λ) (e : Internal Λ) : ℝ :=
  β * ((σ (tail e)).val a * (σ (head e)).val a)

theorem split (β : ℝ) (hw : ∀ x, w x a = 0) (J : K → ↥Λ → ℝ) (σ : Pattern N Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ↥Λ → ℤˣ,
      Real.exp (Wire.action β a Λ w J (Sign.flip a s σ)) =
        (c * ∏ k, Real.cosh (projection (J k) a (Sign.flip a s σ))) *
          ∏ e : Internal Λ, Real.exp (axialBond β a (Sign.flip a s σ) e) := by
  refine ⟨Real.exp (ExternalField.action β Λ w 0 σ - ∑ e, axialBond β a σ e),
    Real.exp_pos _, fun s => ?_⟩
  have h : ExternalField.action β Λ w 0 (Sign.flip a s σ) =
      (ExternalField.action β Λ w 0 σ - ∑ e, axialBond β a σ e) +
        ∑ e, axialBond β a (Sign.flip a s σ) e := by
    rw [ExternalField.Decay.action_eq, ExternalField.Decay.graphAction_flip
      (a := a) (w := fun i : ↥Λ => w i.val) (A := fun i : ↥Λ => (0 : Profile N) i.val)
      (fun i => hw i.val) (fun _ => rfl)]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [axialBond, flip_hidden, flip_hidden]
    ring
  rw [Wire.action, h, Real.exp_add, Real.exp_add, Real.exp_sum, Wire.extra, Real.exp_sum]
  simp only [Real.exp_log (Real.cosh_pos (projection _ _ _))]
  exact mul_right_comm _ _ _

theorem mark_product (β : ℝ) (a : Fin N) (A : Finset Flag.Bond) (σ : Pattern N Λ) :
    Flag.weight β (Flag.bonds Λ) (Flag.axis a σ) A =
      ∏ e : Internal Λ,
        let d := (σ (tail e)).val a * (σ (head e)).val a
        let q := 1 - Real.exp (-(2 * β * max d 0))
        if e.val ∈ A then q else 1 - q := by
  rw [Flag.weight, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h₁ : e.val.1 ∈ Λ := (tail e).property
  have h₂ : target e.val ∈ Λ := (head e).property
  simp only [Flag.prob, Flag.axis, dite_eq_left h₁, dite_eq_left h₂]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet
end
