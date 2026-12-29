module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Bound

/-! The angular shift fixes every digit in the exterior event, including the other digits of the same angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)
open UniqueCFT.Entropy
open Bit (Pair mass value)

variable {ν : State} {β t : ℝ} {i : Bit} {U : Finset Bit}

theorem place_injective : Function.Injective place := by
  intro x y h
  funext j
  fin_cases j
  · exact congrFun h 1
  exact congrFun h 2

theorem value_iff (σ : Bit → Bool) (i : Bit) (a : Bool) :
    σ ∈ cylinder (value i a) ↔ σ i = a := by
  change readPattern {i} σ = value i a ↔ _
  constructor
  · intro h
    exact congrFun h ⟨i,Finset.mem_singleton_self _⟩
  intro h
  funext j
  change σ j.val = a
  rwa [Finset.mem_singleton.mp j.property]

def branch (i : Bit) (a : Bool) (z : UniqueCFT.Entropy.Pattern U) :=
  word ⁻¹' (cylinder (value i a) ∩ cylinder z)

theorem measurable_branch (i : Bit) (a : Bool) (z : UniqueCFT.Entropy.Pattern U) :
    MeasurableSet (branch i a z) :=
  measurable_word ((measurableSet_cylinder _).inter (measurableSet_cylinder _))

theorem mass_eq (ν : State) (i : Bit) (a : Bool) (z : UniqueCFT.Entropy.Pattern U) :
    mass (data ν) i a z = ν.toMeasure.real (branch i a z) := by
  rw [mass,data,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_word
      ((measurableSet_cylinder _).inter (measurableSet_cylinder _))]
  rfl

theorem sibling {a b : Bool} (hc : Comparison ν (place i.1) β) (hi : i ∉ U)
    (z : UniqueCFT.Entropy.Pattern U)
    (h : ∀ u, digit i.2 u = a → digit i.2 (turn t u) = b ∧
      ∀ k ≠ i.2, digit k (turn t u) = digit k u) :
    mass (data ν) i a z ≤ exp (factor β * |t|) * mass (data ν) i b z := by
  rw [mass_eq,mass_eq]
  apply hc t _ _ (measurable_branch ..) (measurable_branch ..)
  intro σ hσ
  obtain ⟨h₁,h₂⟩ := h _ ((value_iff _ _ _).mp hσ.1)
  refine ⟨(value_iff _ _ _).mpr ?_,?_⟩
  · rw [word,move,Function.update_self]
    exact h₁
  change readPattern U (word (move (place i.1) t σ)) = z
  refine Eq.trans ?_ (show readPattern U (word σ) = z from hσ.2)
  funext j
  change digit j.val.2 (move (place i.1) t σ (place j.val.1)) = digit j.val.2 (σ (place j.val.1))
  by_cases he : j.val.1 = i.1
  · rw [he,move,Function.update_self]
    refine h₂ _ (fun hk => hi ?_)
    exact (Prod.ext he hk : j.val = i) ▸ j.property
  rw [move,Function.update_of_ne (place_injective.ne he)]

def price (β : ℝ) (k : ℕ) := factor β * step k / 2

theorem price_nonneg (β : ℝ) (k : ℕ) : 0 ≤ price β k :=
  div_nonneg (mul_nonneg (by unfold factor; positivity) (step_pos k).le) (by norm_num)

theorem Comparison.pair (hc : Comparison ν (place i.1) β) :
    Pair (data ν) i (price β i.2) := by
  intro U hi z
  rw [price,mul_div_cancel₀ _ two_ne_zero]
  constructor
  · simpa only [abs_of_pos (step_pos _)] using
      sibling (a := false) (b := true) (i := i) (t := step i.2) hc hi z fun _ => Angle.raise
  simpa only [abs_neg,abs_of_pos (step_pos _)] using
    sibling (a := true) (b := false) (i := i) (t := -step i.2) hc hi z fun _ => Angle.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end
