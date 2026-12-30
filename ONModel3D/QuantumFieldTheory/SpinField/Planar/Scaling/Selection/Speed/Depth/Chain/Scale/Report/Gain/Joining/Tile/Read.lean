module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Format
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection

/-! One true two-level sample, with the private phase independent
of the letters and the local prefix probabilities evaluated in the
full joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r R R' : ℕ}

open History (Disclosure Stage grade)
open Draw (Tape Cell)
open Trial (Joint)

variable [Fintype U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Θ] {p : Letters A}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) (b : U → B) (θ : Law Θ)
    (l : List (Stage (Word A m × U))) (phase : Θ → Fin l.length → Site)
    (F : ∀ k, Word A k → ℝ) (j n L' : ℕ)

def blank : Joint (Sample A U (8*R') (8*R)) Θ A B R' R where
  Q := experiment h hp K
  θ := θ
  X := Prod.fst
  Y x := lastWord b (record h x).1
  A _ _ _ := 0

def joint : Joint (Sample A U (8*R') (8*R)) Θ A B R' R :=
  let J := blank h hp K b θ
  let T := format h l b K phase
  { J with A := fun t i x => Tape.block J m F L' i x +
      if hi : i ∈ box (8*R) then T.fee J j n t ⟨i,hi⟩ x else 0 }

local notation "J₀" => joint h hp K b θ l phase F j n L'
local notation "T₀" => format h l b K phase

theorem read (t : Θ) (i : Cell R) (x : Sample A U (8*R') (8*R)) :
    (J₀).A t i.val x = Tape.block J₀ m F L' i.val x + (T₀).fee J₀ j n t i x := by
  refine congrArg (Tape.block J₀ m F L' i.val x + ·) ?_
  exact dite_eq_left i.property

omit [Nonempty A] in
private theorem exact_of_image [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {Ω : Type} [Fintype Ω] {q : Letters B} (hq : ∀ S y, 0 < entries q S y)
    (J : Joint Ω Θ A B R' R)
    (h₁ : Image J.Q (Meet.Taylor.table p hp (box (8*R'))) J.X)
    (h₂ : Image J.Q (Meet.Taylor.table q hq (box (8*R))) J.Y) :
    J.Exact p q := by
  constructor
  · intro x
    refine Eq.trans ?_ (h₁ x)
    unfold Meet.Prefix.collect
    exact sum_congr (Meet.Reading.same_filter fun _ => Iff.rfl) (fun _ _ => rfl)
  · intro y
    refine Eq.trans ?_ (h₂ y)
    unfold Meet.Prefix.collect
    exact sum_congr (Meet.Reading.same_filter fun _ => Iff.rfl) (fun _ _ => rfl)

theorem marginals [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    (hr : Reports hp hq H) (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g) :
    (J₀).Exact p q :=
  exact_of_image hp hq J₀ (fine h hp K) (coarse (K := K) (b := b) h hr hK)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
