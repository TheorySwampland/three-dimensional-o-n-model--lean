module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Leading

/-! The two endpoint spaces are spanned by ordinary words on the free side of the cut. No uniform bound in the chosen word is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)
open Letter.Period.Magnetic.Germ (WeakBound)

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Space J →ₗ[J] J}
    {γ : ℝ} {h : J} {B : Spacing}

def Interior (w : Family) : Prop := Plain w ∧ Function.Injective (fun i => (w.2 i).center)

def inside (J : Type) [CommRing J] : Submodule J (Space J) :=
  Submodule.span J (word J '' {w | Interior w})

def outside (L : Space J →ₗ[J] J) : Submodule J (Space J →ₗ[J] J) :=
  Submodule.span J (view L '' {w | Exterior w})

def magnet (J : Type) [CommRing J] : (Fin 2 → J) →ₗ[J] Space J :=
  ∑ i, (LinearMap.proj i : (Fin 2 → J) →ₗ[J] J).smulRight (phi J i)

omit [Algebra ℝ J] in
theorem magnet_apply (c : Fin 2 → J) : magnet J c = ∑ i, c i • phi J i := by
  rw [magnet,LinearMap.sum_apply]
  rfl

omit [Algebra ℝ J] in
theorem view_magnet (O : Family) (c : Fin 2 → J) :
    view L O (magnet J c) = ∑ i, c i * moment L (join O (leaf (Frame.unit,i))) := by
  simp only [magnet_apply,phi,map_sum,map_smul,smul_eq_mul,view_word]

/-- Odd moments vanish under the simultaneous sign change. -/
def Balanced (L : Space J →ₗ[J] J) : Prop :=
  ∀ w : Family, Plain w → Odd w.1 → moment L w = 0

/-- A local insertion with an expansion into separated words and zero
reading against every even exterior. -/
def Polar (L : Space J →ₗ[J] J) (B : Spacing) (x : Space J) : Prop :=
  x ∈ inside J ∧ ∀ O : Family, Exterior O → Even O.1 → ∀ n : ℕ,
    view L O ((radial J B^n) x) = 0

omit [Algebra ℝ J] in
theorem Balanced.even (hb : Balanced L) {I O : Family} (hi : Plain I) (he : Even I.1)
    (ho : Exterior O) (hod : Odd O.1) (B : Spacing) (n : ℕ) :
    view L O ((radial J B^n) (word J I)) = 0 := by
  rw [view_radial]
  exact hb _ (ho.1.join (plain_scale _ hi)) (hod.add_even he)

omit [Algebra ℝ J] in
theorem Balanced.magnet (hb : Balanced L) {O : Family} (ho : Exterior O) (he : Even O.1)
    (c : Fin 2 → J) : view L O (Mark.magnet J c) = 0 := by
  rw [view_magnet]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : Plain (leaf (Frame.unit,i)) := fun _ => rfl
  rw [hb _ (ho.1.join h) (he.add_odd odd_one),mul_zero]

theorem odd_input (t : Short.Leading (moment L) B γ h) {I : Family}
    (hi : Interior I) (ho : Odd I.1) :
    ∃ c : Fin 2 → J, ∀ O : Family, Exterior O →
      Asymptotic (radial J B) γ h (word J I) (magnet J c) (view L O) := by
  obtain ⟨c,hc⟩ := t.odd I hi.1 hi.2 ho
  refine ⟨c,fun O hO => ?_⟩
  simp only [Asymptotic,view_radial,view_magnet]
  exact hc O hO.1 hO.2.1 hO.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
