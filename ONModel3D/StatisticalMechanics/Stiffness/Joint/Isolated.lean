module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Orbit
public import ONModel3D.StatisticalMechanics.Stiffness.Statement

/-! A property of labelled points that is invariant under translations across gaps
propagates to every configuration in which one label is isolated. The other labels
may coincide: coinciding points are moved together. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick

variable {n k : ℕ} {P : Config 2 n → Prop}

theorem gapInvariant_comp (hp : GapInvariant P) (π : Fin n → Fin k) :
    GapInvariant fun z : Config 2 k => P (z ∘ π) := by
  classical
  intro w s t x hg hg'
  let u := Finset.univ.filter fun j => π j ∈ s
  have hu (j : Fin n) : j ∈ u ↔ π j ∈ s := by simp [u]
  have hm : move w s t x ∘ π = move w u t (x ∘ π) := by
    funext j
    by_cases hj : π j ∈ s <;> simp [move, hu, hj]
  have h := hp w u t (x ∘ π) (fun i hi j hj => hg _ (mt (hu i).mpr hi) _ ((hu j).mp hj))
    (by
      rw [← hm]
      exact fun i hi j hj => hg' _ (mt (hu i).mpr hi) _ ((hu j).mp hj))
  rwa [← hm] at h

theorem gapInvariant_isolated (hp : GapInvariant P) (i : Fin n)
    (h : ∀ x : Config 2 n, x i 0 < 0 → (∀ j, j ≠ i → 0 < x j 0) → P x)
    {y : Config 2 n} (hy : ∀ j, j ≠ i → y j ≠ y i) : P y := by
  classical
  let A := Finset.univ.image y
  let π (j : Fin n) : Fin A.card := A.equivFin ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩
  let z (a : Fin A.card) : Point 2 := (A.equivFin.symm a).val
  have hz : z ∘ π = y := by
    funext j
    simp [z, π]
  have hinj : Function.Injective z := fun a b hab =>
    A.equivFin.symm.injective (Subtype.ext hab)
  rw [← hz]
  refine (gapInvariant_comp hp π).of_first (π i) (fun x h0 h1 => ?_) hinj
  refine h _ h0 fun j hj => h1 _ fun he => hy j hj ?_
  have h2 := congrArg z he
  change (z ∘ π) j = (z ∘ π) i at h2
  rwa [hz] at h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
