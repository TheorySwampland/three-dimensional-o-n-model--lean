module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Approx

/-! The two one-sided estimates and the quantum entries use the same
approximations by common angular digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open UniqueCFT.Entropy
open Plane (block layer)
open Plane.Bridge (Config)
open Reveal (seen)
open Redraw (flag)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

abbrev Rim (A P : Finset Sweep.Site) (m : ℕ) := Pattern (block m P \ block m A)
abbrev Head (A P : Finset Sweep.Site) (m : ℕ) := Pattern (block m A) × Rim A P m

def rim (A P : Finset Sweep.Site) (m : ℕ) : Config → Rim A P m :=
  observe (block m P \ block m A)

def head (A P : Finset Sweep.Site) (m : ℕ) (x : Config) : Head A P m :=
  (observe (block m A) x,rim A P m x)

def rest (B P Q : Finset Sweep.Site) (n m : ℕ) (x : Config) :=
  (head B Q m x,observe (block m (layer n) \ (block m P ∪ block m Q)) x)

theorem measurable_rim (A P : Finset Sweep.Site) (m : ℕ) : Measurable (rim A P m) :=
  measurable_observe _

theorem measurable_head (A P : Finset Sweep.Site) (m : ℕ) : Measurable (head A P m) :=
  (measurable_observe _).prodMk (measurable_rim _ _ _)

theorem measurable_rest (B P Q : Finset Sweep.Site) (n m : ℕ) :
    Measurable (rest B P Q n m) :=
  (measurable_head _ _ _).prodMk (measurable_observe _)

def left {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq I]
    (ν : Measure Config) (r : Config → X) (g : Config → Y) (a : X → I) : ℝ :=
  let p (x : X × Y) := ν.real (cell r x.1 ∩ cell g x.2)
  ∑ x, |p x - Redraw.redrawLeft a (fun u => ν.real (cell r u)) p x|

variable {I : Type} [DecidableEq I]

def Face (ν : Measure Config) (A P : Finset Sweep.Site) (a : Config → I)
    (f : ∀ m, Head A P m → I) : Prop :=
  ∀ i, Square ν (fun m x => flag i (f m (head A P m x))) (fun x => flag i (a x))

def Edge (ν : Measure Config) (A P : Finset Sweep.Site) (c : Config → I)
    (f : ∀ m, Rim A P m → I) : Prop :=
  ∀ i, Square ν (fun m x => flag i (f m (rim A P m x))) (fun x => flag i (c x))

def ramp (ν : ProbabilityMeasure Config) (A B P Q : Finset Sweep.Site) (a : Config → I)
    (d : ℝ) : Prop :=
  ∀ (f : ∀ m, Head A P m → I), Face ν.toMeasure A P a f →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      left ν.toMeasure (head A P m) (rest B P Q n m) (Label.tag (f m)) ≤ d

def bank (ν : ProbabilityMeasure Config) (A B P Q : Finset Sweep.Site) (c : Config → I)
    (d : ℝ) : Prop :=
  ∀ (f : ∀ m, Rim A P m → I), Edge ν.toMeasure A P c f →
    ∀ᶠ m : ℕ in atTop, left ν.toMeasure (rim A P m) (rim B Q m) (f m) ≤ d

variable [Fintype I] [Nonempty I] {ν : ProbabilityMeasure Config} {A B P Q : Finset Sweep.Site}
    {a : Config → I} {d : ℝ}

theorem ramp.choose (h : ramp ν A B P Q a d) (ha : A ⊆ P)
    (hm : ∀ i, MeasurableSet[seen P] (a ⁻¹' {i})) :
    ∃ f : ∀ m, Head A P m → I, Face ν.toMeasure A P a f ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        left ν.toMeasure (head A P m) (rest B P Q n m) (Label.tag (f m)) ≤ d := by
  obtain ⟨f,hf⟩ := approx_split (ν := ν.toMeasure) ha hm
  exact ⟨f,hf,h f hf⟩

theorem bank.choose (h : bank ν A B P Q a d)
    (hm : ∀ i, MeasurableSet[seen ↑(P \ A)] (a ⁻¹' {i})) :
    ∃ f : ∀ m, Rim A P m → I, Edge ν.toMeasure A P a f ∧
      ∀ᶠ m : ℕ in atTop, left ν.toMeasure (rim A P m) (rim B Q m) (f m) ≤ d := by
  obtain ⟨f,hf⟩ := approx_ring (ν := ν.toMeasure) hm
  exact ⟨f,hf,h f hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
