module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Capacity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep a second capacity for the physical radius. This records room
at every displaced center before the smaller comparison scale is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open scoped Topology Classical

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    {H B P : ℕ} {C c : ℝ}

def reserve (R : ℕ → ℕ) (s : ℕ) : ℕ := ⌈exp (2*R s)⌉₊

theorem reserve_le (R : ℕ → ℕ) (s : ℕ) :
    1 + (reserve R s:ℝ) ≤ exp (2*R s + 2) := by
  have hu : (reserve R s:ℝ) ≤ exp (2*R s) + 1 :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le
  have hl := one_le_exp (show 0 ≤ 2*(R s:ℝ) by positivity)
  rw [exp_add]
  linarith only [hu,hl,mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos (2*R s)).le]

theorem cap_le (R : ℕ → ℕ) {s : ℕ} {i : ℤ} (hi : i.natAbs ≤ cap (reserve R) s) :
    (cap (reserve R) s:ℝ) ≤ 2 * R (move i s) + 2 :=
  exp_le_exp.mp ((Integrability.fits _ _ _ hi).trans (reserve_le R _))

open Reference MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {Z : ℕ → Letters A} {a₀ : ℕ → ℕ}

theorem choose (h : Geometry.Chosen ν hc ε κ L g w Z N R S a₀)
    (hw : PositiveScale g w) (hj : Common g w J) :
    ∃ J' ≤ J, Common g w J' ∧ J' ≤ (fun s => (cap S s:ℝ)) ∧
      J' ≤ (fun s => (cap (reserve R) s:ℝ)) := by
  have hs := Integrability.common hj
    (Integrability.roomy hw hj (h.large.mono fun _ ht => ht.2.2) h.buffer)
  have hr : ∀ᶠ s in g, exp (2*R s) ≤ 1 + (reserve R s:ℝ) :=
    .of_forall fun _ => (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨shorten (reserve R) (shorten S J),?_,
    Integrability.common hs (Integrability.roomy hw hj hr h.buffer),?_,?_⟩
  · exact fun _ => (min_le_left _ _).trans (min_le_left _ _)
  · exact fun _ => (min_le_left _ _).trans (min_le_right _ _)
  exact fun _ => min_le_right _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
