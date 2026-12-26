module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear

/-! An exterior test and either slot of the reflected form depend on
the two multisets of charged legs. The two signs can be permuted
independently, with no condition on the coefficients of the vectors. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose Legs physical_perm mirrorLegs)

def Same (U V : Vector) : Prop :=
  ∀ f : Term → ℝ, (∀ {a b : Term}, a.1.Perm b.1 → a.2.Perm b.2 → f a = f b) →
    sum U f = sum V f

namespace Same

variable {U V W : Vector}

theorem refl (U : Vector) : Same U U := fun _ _ => rfl

theorem symm (h : Same U V) : Same V U := fun f hf => (h f hf).symm

theorem trans (h₁ : Same U V) (h₂ : Same V W) : Same U W :=
  fun f hf => (h₁ f hf).trans (h₂ f hf)

theorem test (h : Same U V) {K : Type} (ν : State) (z : UnitFn) (n : ℕ)
    (f : K → Dose) (s : Finset K) (P N : Legs) :
    Cloud.test ν z n f s P N U = Cloud.test ν z n f s P N V := by
  apply h
  intro a b hp hn
  have hp' := hp.append_right P
  have hn' := hn.append_right N
  rw [Ring.scaled, Ring.scaled, hp'.length_eq, hn'.length_eq, Replica.Layer.read,
    Replica.Layer.read, physical_perm ν _ hp' hn']

theorem inner_left (h : Same U V) (ν : State) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (W : Vector) :
    inner ν z n i k U W = inner ν z n i k V W := by
  apply h
  intro a b hp hn
  refine congrArg (sum W) (funext fun w => ?_)
  have hp' : (mirrorLegs i k a.1).Perm (mirrorLegs i k b.1) := hp.map _
  have hn' : (mirrorLegs i k a.2).Perm (mirrorLegs i k b.2) := hn.map _
  rw [Ring.gram, Ring.gram, hp.length_eq, hn.length_eq,
    physical_perm ν 0 (hn'.append_right w.1) (hp'.append_right w.2)]

theorem inner_right (h : Same U V) (ν : State) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (W : Vector) :
    inner ν z n i k W U = inner ν z n i k W V := by
  refine congrArg (sum W) (funext fun w => ?_)
  apply h
  intro a b hp hn
  rw [Ring.gram, Ring.gram, hp.length_eq, hn.length_eq,
    physical_perm ν 0 (hp.append_left _) (hn.append_left _)]

end Same
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
