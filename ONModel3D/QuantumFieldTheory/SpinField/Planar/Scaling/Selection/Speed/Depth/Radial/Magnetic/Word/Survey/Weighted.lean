module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Payoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Join

/-! A finite density gives four rows for every record. The
weighted difference of products is exactly the corresponding
conditional determinant averaged against the record test. -/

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
variable (u : Finset (Index w)) (i : Index w) (f : Record Y w A → ℝ)

local notation "V" => sites K Y w

open WordJet (Direction)
open PowerSeries
open Density (mass)
variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ↥(sites K Y w) → A)
    (F : Ω → Direction)

def weighted {S : Finset Site} (p : Ω → ℝ) (X : Ω → ↥S → A) (F : Ω → Direction)
    (g : (↥S → A) → ℝ) := ∑ y, C (p y * g (X y)) * F y

def defect (U : ((↥V → A) → ℝ) → Direction) (o : Record Y w A) :=
  let g := outside K Y m w (insert i u) o
  U (fun x => margin K Y w o i x * marker K Y m w i x) * U g -
    U (margin K Y w o i) * U (fun x => marker K Y m w i x * g x)

def trial (y : Output Y w A i × Ω) := payoff K Y m w u i f y.1 (X y.2)

local notation "P" => Cross.pair p (draw K Y w i ∘ X)

theorem trial_row (z : Output Y w A i) (g : (↥V → A) → ℝ) :
    Cross.row P Prod.fst (F ∘ Prod.snd)
      (fun y => g (X y.2) * trial K Y m w u i f X y) z =
    ∑ o : Record Y w A with o i = z, C (f o) * weighted p X F
      (fun x => g x * outside K Y m w (insert i u) o x) := by
  rw [Cross.row_prod]
  simp only [weighted,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change C (p y * singleDraw K Y w i z (X y) *
    (g (X y) * payoff K Y m w u i f z (X y))) * F y = _
  rw [mul_mul_mul_comm,payoff_mul,mul_sum,map_sum,sum_mul]
  refine sum_congr rfl fun o _ => ?_
  simp only [map_mul]
  ring

theorem trial_det :
    Cross.determinant P Prod.fst (F ∘ Prod.snd)
      (marker K Y m w i ∘ X ∘ Prod.snd) (trial K Y m w u i f X) =
    ∑ o : Record Y w A, C (f o) *
      C (Cross.base P Prod.fst (o i))⁻¹ * defect K Y m w u i (weighted p X F) o := by
  rw [Cross.row_formula]
  conv_rhs =>
    rw [← sum_fiberwise _ (fun o : Record Y w A => o i)]
  refine sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [trial_row K Y m w u i f p X F z (marker K Y m w i)]
  have he := trial_row K Y m w u i f p X F z (fun _ => 1)
  simp only [one_mul] at he
  rw [he,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun o ho => ?_
  rw [Cross.row_prod,Cross.row_prod,defect,← (mem_filter.mp ho).2]
  simp only [weighted,Function.comp_apply,Cross.pair,margin,mul_one,mul_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
