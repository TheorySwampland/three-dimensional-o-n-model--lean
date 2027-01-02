module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Partition
import Mathlib.Tactic.Abel

/-! The retained measurement and the two discarded sums use the same word, unperturbed series and directed offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset WordJet PowerSeries Reference
open Survey (Index)
open Fold.Density (sheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a n : ℕ} {δ R : ℝ} {p : List Signal.Mark}
    (K : Channel a A) (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

local notation "T" => Survey.panel K Y m p
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "c₀" => C (1/2:ℝ) * Profile.Panel.series T G x

def retained (p : List Signal.Mark) (δ R : ℝ) :=
  let T₀ := Survey.panel K Y m p
  interior p δ R (magnetic T₀ U s j V x y)
    (fun i c => C (1/2:ℝ) * T₀.series (Profile.test U s (-(j:ℤ))) x *
      reference T₀ U s j V x y c i)

theorem single (P : Profile.Panel A) (c : Site) :
    sheet P U s j V x y c = magnetic P U s j V x y c -
      ∑ i ∈ P.legs, C (1/2:ℝ) * P.series G x * reference P U s j V x y c i := by
  rw [reading,Finset.mul_sum]

theorem split (h : Placed p δ R) (hn : ⌊R⌋₊ ≤ n) :
    (∑ c ∈ box n, sheet T U s j V x y c) - retained K Y m U s j V x y p δ R =
      (∑ c ∈ box n \ box ⌊R⌋₊, sheet T U s j V x y c) +
        ∑ i : Index p, ∑ v ∈ offsets (p.get i).2.1 δ,
          near T U s j V x y (p.get i).1 (p.get i).2.1 i v := by
  have he (c : Site) : sheet T U s j V x y c = magnetic T U s j V x y c -
      ∑ i : Index p, c₀ * reference T U s j V x y c i := by
    exact single U s j V x y T c
  simp only [he,retained,near,mul_add]
  exact h.partition hn (magnetic T U s j V x y)
    (fun i c => c₀ * reference T U s j V x y c i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
