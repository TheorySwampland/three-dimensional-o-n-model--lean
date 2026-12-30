module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier

/-! An annulus on full records with three choices of sitewise information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset
open scoped Classical

variable {X W Y Z A : Type} {i : Site} {m n : ℕ} {E : ℝ}

/-- The complete, mandatory, and permitted records at a site. -/
structure Ports (X : Type) where
  all : Site → X → X → Prop
  visible : Site → X → X → Prop
  kept : Site → X → X → Prop

structure Ports.Test (P : Ports X) (I V : Finset Site)
    (f : X → Y) (a : X → A) (g : Y → Z) : Prop where
  center : ∀ x y, (∀ j ∈ I, P.all j x y) → a x = a y
  visible : ∀ x y, g (f x) = g (f y) → ∀ j ∈ V \ I, P.visible j x y
  short : ∀ x y, (∀ j ∈ I, P.all j x y) → (∀ j ∈ V \ I, P.kept j x y) → g (f x) = g (f y)
  long : ∀ x y, g (f x) = g (f y) → (∀ j ∉ V, P.all j x y) → f x = f y

/-- Conditional variation of an arbitrary central observation under
additional information read from the exterior. -/
def Deep [Fintype X] (p : X → ℝ) (P : Ports X) (i : Site) (m n : ℕ) (E : ℝ) : Prop :=
  ∀ {A Y Z : Type} [Fintype A] (f : X → Y) (a : X → A) (g : Y → Z),
    P.Test (Trace.window m i) (Trace.window n i) f a g → Trace.cost univ p f a g ≤ E

/-- A projection preserves the information restrictions in a test. -/
structure Ports.Projects (P : Ports X) (Q : Ports W) (π : X → W) : Prop where
  all : ∀ j x y, P.all j x y → Q.all j (π x) (π y)
  visible : ∀ j x y, Q.visible j (π x) (π y) → P.visible j x y
  kept : ∀ j x y, P.kept j x y → Q.kept j (π x) (π y)

variable [Fintype X] [Fintype W] {p : X → ℝ} {q : W → ℝ} {π : X → W}

/-- Equality in distribution along a readout, tested against all functions. -/
def Ports.Draws (p : X → ℝ) (q : W → ℝ) (π : X → W) : Prop :=
  ∀ G : W → ℝ, ∑ x, p x * G (π x) = ∑ w, q w * G w

namespace Ports.Draws

theorem mass (h : Ports.Draws p q π) (f : W → Y) (y : Y) :
    Trace.mass univ p (f ∘ π) y = Trace.mass univ q f y := by
  simpa only [Trace.mass,sum_filter,Function.comp_apply,mul_ite,mul_one,mul_zero]
    using h (fun w => if f w = y then 1 else 0)

theorem conditional (h : Ports.Draws p q π) (f : W → Y) (a : W → A) (y : Y) (b : A) :
    Trace.conditional univ p (f ∘ π) (a ∘ π) y b = Trace.conditional univ q f a y b :=
  congrArg₂ (· / ·) (h.mass (Trace.joint f a) (y,b)) (h.mass f y)

theorem cost [Fintype A] (h : Ports.Draws p q π) (f : W → Y) (a : W → A) (g : Y → Z) :
    Trace.cost univ p (f ∘ π) (a ∘ π) g = Trace.cost univ q f a g := by
  unfold Trace.cost
  simp only [← Function.comp_assoc,h.conditional,Function.comp_apply]
  exact h (fun w => ∑ b, |Trace.conditional univ q f a (f w) b -
    Trace.conditional univ q (g ∘ f) a (g (f w)) b|)

end Ports.Draws

theorem Deep.project {P : Ports X} {Q : Ports W} (h : Deep p P i m n E)
    (hh : Ports.Draws p q π) (hk : P.Projects Q π) : Deep q Q i m n E := by
  intro A Y Z _ f a g ht
  rw [← hh.cost]
  refine h _ _ _ ⟨?_,?_,?_,?_⟩
  · exact fun x y he => ht.center _ _ fun j hj => hk.all j x y (he j hj)
  · exact fun x y he j hj => hk.visible j x y (ht.visible _ _ he j hj)
  · exact fun x y he hv => ht.short _ _ (fun j hj => hk.all j x y (he j hj))
      fun j hj => hk.kept j x y (hv j hj)
  exact fun x y he hv => ht.long _ _ he fun j hj => hk.all j x y (hv j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
