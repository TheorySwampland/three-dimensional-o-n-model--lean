module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Operation

/-! The nonlinear source of a given degree is tempered on the
time-reversed pair of moving laws, provided every lower input is
tempered on the original pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference MeasureTheory NonGaussian
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update.Ring (Physical Step)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {q : ℕ → ℕ → Letters A} {m : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η κ : ℝ} {hc : Meet.Mixing.Interior K} {n : ℕ}

def following (q : ℕ → ℕ → Letters A) (s i : ℕ) := q s (i+1)

abbrev Fields (X : Type) (q : ℕ → ℕ → Letters A) := ∀ s, X → Field (q s)
abbrev Laws (A X : Type) (S : ℕ → ℕ) := ∀ s, X → Law A (S s)

variable (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    {Y : Fields X q} {F : Laws A X S}

def input (Y : Fields X q) (F : Laws A X S) (d : ℕ) : Panel A X S :=
  fun s x j => point hκ (hq s) (Y s x) (F s x) j d

def forcing (hc : Meet.Mixing.Interior K) (Y : Fields X q) (F : Laws A X S)
    (d : ℕ) : Panel A X S :=
  fun s x j => source hc hκ (hq s) (Y s x) (F s x) d j

theorem forcing_tame (hr : Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (h : ∀ d < n, Tame l R q (following q) (input hκ hq Y F d)) :
    Tame l R (following q) q (forcing hκ hq hc Y F n) := by
  let P (t : ℝ) : Panel A X S := fun s x i =>
    curve (fun d => input hκ hq Y F d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) := Tame.curve h t
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i =>
    Update.Power.update hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
      (S s) (d+1) (P t s x i)
  have ht' (d : ℕ) (t : ℝ) : Tame l R (following q) q (T d t) :=
    (hp t).operation hr ht (fun s i => positive (hq s i) hκ)
      (fun s i => positive (hq s (i+1)) hκ) (Nat.succ_pos d)
  exact Tame.sum (J := range n)
    (U := fun d s x i => Update.Power.extract ((n+1)^2) (n+1) (fun t => T d t s x i))
    (fun d _ => Tame.coefficient (ht' d) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
