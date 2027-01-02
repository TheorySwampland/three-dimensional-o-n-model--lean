module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the discarded terms of one measured word. Each leg contributes one near value and one far reference. The magnetic tail is charged once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset WordJet PowerSeries Reference
open Survey (Index)
open Fold.Density (sheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a n k : ℕ} {δ R Z : ℝ} {p : List Signal.Mark}
    (K : Channel a A) (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

local notation "T" => Survey.panel K Y m p
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "c₀" => C (1/2:ℝ) * Profile.Panel.series T G x

theorem charge (h : Placed p δ R) (hn : ⌊R⌋₊ ≤ n) (hb : p.length ≤ j)
    (hZ : 0 ≤ Z)
    (h₁ : ∀ i : Index p, testNorm k 1 (∑ v ∈ offsets (p.get i).2.1 δ,
          near T U s j V x y (p.get i).1 (p.get i).2.1 i v) ≤ Z)
    (h₂ : testNorm k 1 (∑ c ∈ box n \ box ⌊R⌋₊, magnetic T U s j V x y c) ≤ Z)
    (h₃ : ∀ i : Index p, testNorm k 1
      (∑ c ∈ box n \ box ⌊R⌋₊, c₀ * reference T U s j V x y c i) ≤ Z) :
    testNorm k 1 ((∑ c ∈ box n, sheet T U s j V x y c) -
      retained K Y m U s j V x y p δ R) ≤ (1+2*(j:ℝ))*Z := by
  have hs (f : Index p → Direction) (hf : ∀ i, testNorm k 1 (f i) ≤ Z) :
      testNorm k 1 (∑ i, f i) ≤ (j:ℝ)*Z := by
    refine (map_sum_le_sum ..).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hZ
  have he : (∑ c ∈ box n \ box ⌊R⌋₊, sheet T U s j V x y c) =
      (∑ c ∈ box n \ box ⌊R⌋₊, magnetic T U s j V x y c) -
        ∑ i : Index p, ∑ c ∈ box n \ box ⌊R⌋₊, c₀ * reference T U s j V x y c i := by
    have hx (c : Site) : sheet T U s j V x y c = magnetic T U s j V x y c -
        ∑ i : Index p, c₀ * reference T U s j V x y c i := single U s j V x y T c
    simp only [hx,sum_sub_distrib]
    rw [sum_comm (s := box n \ box ⌊R⌋₊) (t := univ)]
  rw [split K Y m U s j V x y h hn,he]
  exact (map_add_le_add ..).trans ((add_le_add ((map_sub_le_add ..).trans
    (add_le_add h₂ (hs _ h₃))) (hs _ h₁)).trans_eq (by ring))

theorem Placed.offset_subset (h : Placed p δ R) (hn : ⌊R⌋₊ ≤ n) (i : Index p) :
    offsets (p.get i).2.1 δ ⊆ box n :=
  (subset_union_left.trans (h.axial i)).trans (Critical.Cut.box_subset hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
