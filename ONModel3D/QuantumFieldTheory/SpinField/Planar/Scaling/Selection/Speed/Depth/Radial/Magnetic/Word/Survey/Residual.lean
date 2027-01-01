module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Device

/-! The reports other than the chosen leg retain all their private
data. Their product is normalized at each input letter array. -/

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

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

open UniqueCFT.Report (Reads)
variable (i : Index w)

abbrev Other (w : List Signal.Mark) (i : Index w) := {j : Index w // j ≠ i}

abbrev Remaining (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (A : Type)
    (i : Index w) := ∀ j : Other w i, Output Y w A j.val

def remainder : R ≃ Output Y w A i × Remaining Y w A i :=
  Equiv.piSplitAt i (Output Y w A)

def residual (x : ↥V → A) : Law (Remaining Y w A i) where
  mass t := ∏ j : Other w i, singleDraw K Y w j.val (t j) x
  positive t := prod_pos fun j _ => (draw K Y w j.val x).positive (t j)
  total := by
    unfold singleDraw
    rw [← Fintype.prod_sum]
    simp [Law.total]

theorem residual_split (o : R) (x : ↥V → A) :
    joint K Y w o x = singleDraw K Y w i (o i) x *
      (residual K Y w i x).mass (fun j => o j.val) := by
  rw [joint,← mul_prod_erase _ _ (mem_univ i)]
  exact congrArg (singleDraw K Y w i (o i) x * ·)
    (Finset.prod_subtype (univ.erase i) (p := fun j => j ≠ i) (by simp) (margin K Y w o · x))

abbrev legRegion (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site) (a : Signal.Mark) :=
  inputs K (Y a).2 (Y a).1

def focused := univ.filter (fun j : ↥V => j.val ∈ legRegion K Y (w.get i))

theorem focused_read (z : Output Y w A i) :
    Reads (focused K Y w i) (singleDraw K Y w i z) := by
  intro x y h
  unfold singleDraw draw
  congr 2
  funext j
  exact h _ (mem_filter.mpr ⟨mem_univ _,j.property⟩)

theorem other_read (hd : ∀ j, j ≠ i → Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    (t : Remaining Y w A i) :
    Reads (focused K Y w i)ᶜ (fun x => (residual K Y w i x).mass t) := by
  intro x y h
  change (∏ j : Other w i, singleDraw K Y w j.val (t j) x) = ∏ j : Other w i, singleDraw K Y w j.val (t j) y
  refine prod_congr rfl (fun j _ => focused_read K Y w j.val (t j) x y (fun u hu => h _ ?_))
  exact mem_compl.mpr (fun hv => disjoint_left.mp (hd j.val j.property)
    (mem_filter.mp hv).2 (mem_filter.mp hu).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
