module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Quadratic

/-! Split at the first of two targets. On the branch stopping
at the second target, none of the first target's radii has been spent.
Only this branch needs a deletion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Loss

variable {I E : Type}

private def route (A B : I → Prop) (p : Entry (fun i => A i ∨ B i)) : Entry A ⊕ Entry B :=
  if h : A p.val.2 then
    .inl ⟨p.val,h,fun i hi hu => p.property.2.1 i hi (.inl hu),p.property.2.2⟩
  else
    .inr ⟨p.val,p.property.1.resolve_left h,
      fun i hi hu => p.property.2.1 i hi (.inr hu),p.property.2.2⟩

private theorem route_injective (A B : I → Prop) : Function.Injective (route A B) := by
  let u : Entry A ⊕ Entry B → List I × I := Sum.elim Subtype.val Subtype.val
  have h (p : Entry (fun i => A i ∨ B i)) : u (route A B p) = p.val := by
    unfold route
    split <;> rfl
  exact fun p q he => Subtype.ext ((h p).symm.trans ((congrArg u he).trans (h q)))

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {a b : I} {A B : I → Prop} {q : I → ℝ}

private def value (a : I) (q : I → ℝ) (F : I → (I → ℝ) → ℝ≥0∞) (p : Entry A) :=
  arrival G q a p.val.2 p.val.1 (fun t => F p.val.2 (t 0))

theorem split {p₀ : I → ℝ} (hp : 0 ≤ p₀) (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ i, ¬ A i → q i = 1)
    {U F H : I → (I → ℝ) → ℝ≥0∞} (hH : ∀ j, Measurable (H j))
    (hu : ∀ j, A j → ∀ r, 0 ≤ r → r ≤ p₀ → r j = p₀ j → U j r ≤ F j r)
    (hv : ∀ j, B j → ¬ A j → ∀ r, 0 ≤ r → r ≤ p₀ → r j = p₀ j → U j r ≤ H j (q*r)) :
    enter G p₀ a (fun i => A i ∨ B i) U ≤ enter G p₀ a A F + enter G (q*p₀) a B H := by
  let f : Entry A ⊕ Entry B → ℝ≥0∞ :=
    Sum.elim (value G a p₀ F) (value G a (q*p₀) H)
  have hs : (∑' p, f p) = enter G p₀ a A F + enter G (q*p₀) a B H := by
    rw [Summable.tsum_sum (CompleteLattice.summable) (CompleteLattice.summable)]
    rfl
  rw [← hs]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (route_injective A B) f)
  refine tsum_le_tsum fun p => ?_
  unfold route
  split
  · rename_i h
    change _ ≤ arrival G p₀ a p.val.2 p.val.1 (fun t => F p.val.2 (t 0))
    exact arrival_mono G hp fun t hr h₁ he =>
      hu _ h _ hr h₁ (he _ (fun hi => p.property.2.1 _ hi p.property.1))
  · rename_i h
    change _ ≤ arrival G (q*p₀) a p.val.2 p.val.1 (fun t => H p.val.2 (t 0))
    refine le_trans ?_ (arrival_delete_from G hp hq hQ a p.val.2 (u := p.val.1)
      (fun i hi => ht _ fun h' => p.property.2.1 i hi (.inl h')) (hH _))
    exact arrival_mono G hp fun t hr h₁ he =>
      hv _ (p.property.1.resolve_left h) h _ hr h₁
        (he _ (fun hi => p.property.2.1 _ hi p.property.1))

theorem end_mass (hq : 0 ≤ q) (a b : I) :
    enter G q a (· = b) (fun j r => ENNReal.ofReal (response G r j b)) =
      ENNReal.ofReal (response G q a b) := by
  rw [← visit_self G hq]
  exact terminal_visit G hq a rfl

theorem end_unit (a b : I) : enter G 1 a (· = b) (fun _ _ => 1) =
    ENNReal.ofReal (response G 1 a b) := by
  rw [← end_mass G zero_le_one]
  apply le_antisymm <;> refine enter_mono G zero_le_one ?_
  · rintro j rfl r hr _ he
    rw [response_self G hr, he _ rfl, Pi.one_apply, ENNReal.ofReal_one]
  · rintro j rfl r hr _ he
    rw [response_self G hr, he _ rfl, Pi.one_apply, ENNReal.ofReal_one]

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
