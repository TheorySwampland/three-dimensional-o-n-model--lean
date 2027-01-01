module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Individual

/-! It suffices to estimate a single leg on its own ring and
the total output density. There is no change of measure for
rare single-leg events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open WordJet (Direction testNorm)
open PowerSeries
open Profile (base unitSeries gauge test)
open Meet.Mixing (mean)
open Density (mass)
variable [MeasurableSpace A]
    {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Expansion σ A X) (s : σ) (n : ℤ)
    (p q : Letters A) (x : X) (k d : ℕ)
local notation "V" => sites K Y w
local notation "G" => Profile.test U s n
local notation "Q" => base ∘ G
local notation "P" => mean p V
local notation "T" => panel K Y m w

def massCost (o : Record Y w A) :=
  1 + testNorm k 1 (unitSeries (G (joint K Y w o)) x)

def legCost (i : Index w) (z : Output Y w A i) :=
  let g := singleDraw K Y w i z
  let h := reference K Y m w i
  let r := (base (G g) * Real.sqrt (base (G h)))⁻¹
  1 + testNorm k 1 (unitSeries (G g) x) + testNorm k 1 (unitSeries (G h) x) +
    testNorm k 1 (C r * G (fun y => g y * marker K Y m w i y) x)

def Paid (H : ℝ) :=
  (∑ o, mass (joint K Y w) q o * massCost K Y w U s n x k o ^ d) ≤ H ∧
  ∀ i, (∑ z, mass (singleDraw K Y w i) q z * legCost K Y m w U s n x k i z ^ d) ≤ H

variable (hq : (panel K Y m w).Positive (base ∘ Profile.test U s n))
    (hu : (panel K Y m w).Positive (mean p (sites K Y w)))

local notation "W" => Panel.ordinary T G P (Profile.test_graded U s n) hq hu

theorem paid {H : ℝ} (h₀ : (base ∘ Profile.test U s n) = mean q V) (h : Paid K Y m w U s n q x k d H) :
    ∀ i ∈ (W).legs.insertNone,
    ∑ o ∈ (W).atoms, (W).q o * gauge W k x o i ^ d ≤ H := by
  have he (o : Record Y w A) : (W).q o = mass (joint K Y w) q o :=
    congrFun h₀ (joint K Y w o)
  intro i _
  cases i with
  | none =>
    exact le_trans (le_of_eq (sum_congr rfl fun o _ => congrArg
      (· * massCost K Y w U s n x k o ^ d) (he o))) h.1
  | some i =>
    refine le_trans (le_of_eq (sum_congr rfl fun o _ => ?_))
      ((single_mass K Y w q i (fun z => legCost K Y m w U s n x k i z ^ d)).trans_le (h.2 i))
    exact congrArg (· * legCost K Y m w U s n x k i (o i) ^ d) (he o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
