module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Rows

/-! Changing the real magnetic unit scales the determinant by
one copy for the selected marker and one for each remaining raw
mark. The normalization of the underlying law is unchanged. -/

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
variable (u : Finset (Index w)) (i : Index w)

local notation "V" => sites K Y w

open PowerSeries
open Density (mass)
open WordJet (Direction testNorm test_scale)
variable [MeasurableSpace A] (q : Letters A)
    (U : ((↥(sites K Y w) → A) → ℝ) → Direction)
local notation "M₁" => mass (singleDraw K Y w i) q
local notation "M₂" => mass (joint K Y w) q

variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (X : Ω → ↥(sites K Y w) → A) (F : Ω → Direction)

omit [MeasurableSpace A] in
theorem weighted_scale (r : ℝ) (g : (↥V → A) → ℝ) :
    weighted p X F (fun x => r * g x) = C r * weighted p X F g := by
  unfold weighted
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [map_mul]
  ring

omit [MeasurableSpace A] in
theorem outside_scale (r : ℝ) (o : Record Y w A) (x : ↥V → A) :
    outside K Y (fun c a => r * m c a) w u o x =
      r^uᶜ.card * outside K Y m w u o x := by
  simp only [outside,marker,prod_mul_distrib,prod_const]
  ring

theorem divided_scale (r : ℝ) (o : Record Y w A) :
    divided K Y (fun c a => r * m c a) w u i q (weighted p X F) o =
      C (r * r^(insert i u)ᶜ.card) * divided K Y m w u i q (weighted p X F) o := by
  have h₁ : marker K Y (fun c a => r * m c a) w i = fun x => r * marker K Y m w i x := rfl
  have h₂ : outside K Y (fun c a => r * m c a) w (insert i u) o = fun x =>
      r^(insert i u)ᶜ.card * outside K Y m w (insert i u) o x := funext (outside_scale K Y m w (insert i u) r o)
  dsimp only [divided,defect]
  rw [h₁,h₂]
  simp only [mul_left_comm (margin K Y w o i _) r,mul_mul_mul_comm r (marker K Y m w i _)
    (r^(insert i u)ᶜ.card),weighted_scale,map_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
