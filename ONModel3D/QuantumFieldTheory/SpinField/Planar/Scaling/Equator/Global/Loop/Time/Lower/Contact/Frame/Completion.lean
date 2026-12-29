module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Relation

/-! Completing a triple gives bijective coordinate slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

variable {A B C D : Type*} {R : A → B → C → D → Prop}

namespace UniqueCompletion

def value (h : UniqueCompletion R) (a : A) (b : B) (c : C) : D :=
  (h.fourth a b c).choose

theorem value_eq (h : UniqueCompletion R) (a : A) (b : B) (c : C) (d : D) :
    h.value a b c = d ↔ R a b c d :=
  (h.fourth a b c).choose_eq_iff

theorem slice_bijective {X Y : Type*} {S : X → Y → Prop} {f : X → Y}
    (hf : ∀ x y, f x = y ↔ S x y) (hs : ∀ y, ∃! x, S x y) : Function.Bijective f := by
  constructor
  · intro x x' he
    exact (hs (f x')).unique ((hf x _).mp he) ((hf x' _).mp rfl)
  · intro y
    obtain ⟨x,hx⟩ := (hs y).exists
    exact ⟨x,(hf x y).mpr hx⟩

def firstEquiv (h : UniqueCompletion R) (b : B) (c : C) : A ≃ D :=
  Equiv.ofBijective (fun a => h.value a b c) (slice_bijective (fun a d => h.value_eq a b c d) (h.first b c))

def secondEquiv (h : UniqueCompletion R) (a : A) (c : C) : B ≃ D :=
  Equiv.ofBijective (fun b => h.value a b c) (slice_bijective (fun b d => h.value_eq a b c d) (h.second a c))

def thirdEquiv (h : UniqueCompletion R) (a : A) (b : B) : C ≃ D :=
  Equiv.ofBijective (fun c => h.value a b c) (slice_bijective (fun c d => h.value_eq a b c d) (h.third a b))

end UniqueCompletion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
