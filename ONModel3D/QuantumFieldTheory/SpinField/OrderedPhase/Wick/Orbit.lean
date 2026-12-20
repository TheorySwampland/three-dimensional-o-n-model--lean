module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Suffix
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Untie
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Topology.LocallyConstant.Basic

/-! A gap-invariant predicate is locally constant on the labelled
configuration space away from collisions. Preconnectedness propagates
its value from a configuration with one isolated label. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation

variable {n : ℕ} {P : Config 2 n → Prop}

theorem GapInvariant.iff_of_injective (hp : GapInvariant P) {x y : Config 2 n}
    (hx : Function.Injective x) (hy : Function.Injective y) : P x ↔ P y := by
  let S := {z : Config 2 n | Function.Injective z}
  have : PreconnectedSpace S :=
    Subtype.preconnectedSpace (UniqueCFT.isPreconnected_distinct_config n)
  have hc : IsLocallyConstant (fun z : S => P z.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    have h := hp.constantNear hp.constantNear_of_untied z.property
    exact ((continuous_subtypeVal.tendsto z).eventually h).mono fun _ he => propext he
  exact Iff.of_eq (hc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩)

theorem GapInvariant.of_first (hp : GapInvariant P) (i : Fin n)
    (h : ∀ x, x i 0 < 0 → (∀ j, j ≠ i → 0 < x j 0) → P x)
    {y : Config 2 n} (hy : Function.Injective y) : P y := by
  let x : Config 2 n := fun j => ![if j = i then -1 else 1, (j.val : ℝ), 0]
  have hx : Function.Injective x := by
    intro a b hab
    have he : (a.val : ℝ) = b.val := congrFun hab 1
    exact Fin.val_injective (by exact_mod_cast he)
  exact (hp.iff_of_injective hx hy).mp (h x (by simp [x]) fun j hj => by simp [x,hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
