module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Cut

/-! Reflection-equivariant truncation of the linear response. A test
strictly inside the positive region may only retain output cells on its
own side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open Finset
open scoped Classical

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {T : Tilt Ω}

theorem Split.weight_all (R : Split T) (hf : Function.Involutive R.flip)
    (hp : Function.Involutive R.pair) (i : Fin T.size) (x : Ω) :
    T.weight i (R.flip x) = T.weight (R.pair i) x := by
  by_cases hi : i ∈ R.side
  · exact R.weight i hi x
  have him : i ∈ R.side.image R.pair := by rwa [R.image, mem_compl]
  obtain ⟨j, hj, rfl⟩ := mem_image.mp him
  simpa only [hf x, hp j] using (R.weight j hj (R.flip x)).symm

namespace Cut

variable {R : Split T} {P : Cut T} {f g : SpinTest 2}

/-- Support conditions on the retained entries, with no conditions on
the response to fields in discarded source cells. -/
def Supported (P : Cut T) (R : Split T) (f : SpinTest 2) : Prop :=
  ∀ i j, P.keep i j →
    (i ∈ R.side → ∀ x y, R.agree x y → P.piece i j x f = P.piece i j y f) ∧
    (i ∉ R.side → ∀ x, P.piece i j x f = 0)

theorem Supported.local (h : P.Supported R f) {x y : Ω} (hxy : R.agree x y) :
    P.trial.observable x f = P.trial.observable y f := by
  rw [Tilt.observable_apply, Tilt.observable_apply]
  refine sum_congr rfl fun i _ => ?_
  change (T.weight i x)⁻¹ * (∑ j, P.part i j x) f =
    (T.weight i y)⁻¹ * (∑ j, P.part i j y) f
  rw [sum_apply, sum_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hk : P.keep i j
  · simp only [part, hk, ite_true]
    by_cases hi : i ∈ R.side
    · rw [R.local_weight i hi x y hxy, (h i j hk).1 hi x y hxy]
    · rw [(h i j hk).2 hi x, (h i j hk).2 hi y, mul_zero, mul_zero]
  simp [part, hk]

/-- The cut respects the mirror on *both* indices. This suffices to
identify reflected windows exactly, not just in the weak limit. -/
theorem Supported.visible (h : P.Supported R f)
    (hf : Function.Involutive R.flip) (hp : Function.Involutive R.pair)
    (hk : ∀ i j, P.keep i j ↔ P.keep (R.pair i) (R.pair j))
    (he : ∀ i j, P.keep i j → ∀ x, P.piece i j (R.flip x) f =
      P.piece (R.pair i) (R.pair j) x g) :
    (P.split R).Visible f g := by
  refine ⟨fun _ _ hxy => h.local hxy, ?_⟩
  intro x
  change P.trial.observable (R.flip x) f = _
  rw [Tilt.observable_apply, Tilt.observable_apply]
  change (∑ i : Fin T.size, (T.weight i (R.flip x))⁻¹ * (∑ j, P.part i j (R.flip x)) f) =
    ∑ i : Fin T.size, (T.weight i x)⁻¹ * (∑ j, P.part i j x) g
  conv_rhs => rw [← Equiv.sum_comp R.pair]
  refine sum_congr rfl fun i _ => ?_
  rw [R.weight_all hf hp, sum_apply, sum_apply]
  apply congrArg (fun t : ℝ => (T.weight (R.pair i) x)⁻¹ * t)
  conv_rhs => rw [← Equiv.sum_comp R.pair]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : P.keep i j
  · simp only [part, hij, (hk i j).mp hij, ite_true, he i j hij x]
  simp [part, hij, mt (hk i j).mpr hij]

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
