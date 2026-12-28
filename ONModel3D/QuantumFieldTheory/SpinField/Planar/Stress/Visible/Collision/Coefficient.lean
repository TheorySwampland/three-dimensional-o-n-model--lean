module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# Collision of two conserved symmetric tensors

Write the normal coordinate as the first point minus the second.
Testing either order of the two divergences on a normal quadratic
gives compatibility of the first-order contact coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Matrix

abbrev Coefficient := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- The last two indices belong to the undifferentiated tensor. -/
def SymmetricTail (C : Coefficient) : Prop :=
  ∀ a j k l, C a j k l = C a j l k

/-- The first pair records the normal derivative and the free index. -/
def SymmetricHead (C : Coefficient) : Prop :=
  ∀ a j k l, C a j k l = C j a k l

def Compatible (C D : Coefficient) : Prop :=
  ∀ a j k l, C a j k l + C k j a l + D a l k j + D k l a j = 0

variable {C D : Coefficient} {M : Tensor}

/-- A tensor antisymmetric in its first two indices and symmetric
in its last two vanishes. -/
theorem vanishes {ι : Type*} (F : ι → ι → ι → ℝ)
    (ha : ∀ i j k, F i j k + F j i k = 0) (hs : ∀ i j k, F i j k = F i k j)
    (i j k : ι) : F i j k = 0 := by
  have h₁ := ha i j k
  have h₂ := ha j k i
  have h₃ := ha k i j
  rw [hs j i k] at h₁
  rw [hs k j i] at h₂
  rw [hs i k j] at h₃
  linarith only [h₁, h₂, h₃]

theorem Compatible.eq_neg (h : Compatible C D) (hc : SymmetricTail C)
    (hd : SymmetricHead D) (a j k l : Fin 3) : C a j k l = -D k l a j := by
  rw [eq_neg_iff_add_eq_zero]
  refine vanishes (fun a k l => C a j k l + D k l a j) ?_ ?_ a k l
  · intro i u v
    linarith only [h i j u v]
  · intro i u v
    rw [hc i j u v, hd u v i j]

theorem Compatible.symmetric (h : Compatible C D) (hc : SymmetricTail C)
    (hd : SymmetricTail D) (hrot : SymmetricHead D) : SymmetricHead C := by
  intro a j k l
  rw [h.eq_neg hc hrot, h.eq_neg hc hrot j, hd k l]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
