module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Real

/-! An exact tower identity on the common finite cylinder. Replace
one conditional forecast at a time, leaving the marks on the other
sites inside their original joint law. -/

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
open WordJet (Direction)
open PowerSeries
variable {ι : Type} (ρ : MvPowerSeries ι ℝ →+* Direction)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ)

def read (S : Finset Site) (f : (↥S → A) → ℝ) := ρ (Profile.scalar p f)

theorem read_sum {O : Type} {S : Finset Site} (s : Finset O)
    (f : O → (↥S → A) → ℝ) :
    (∑ o ∈ s, read ρ p S (f o)) = read ρ p S (fun x => ∑ o ∈ s, f o x) := by
  unfold read Profile.scalar
  rw [← map_sum,sum_comm]
  simp only [map_sum,sum_mul]

local notation "V" => sites K Y w
local notation "T" => panel K Y m w

def conditional (o : Record Y w A) (i : Index w) := (T).conditional ρ p o i

def forecast (u : Finset (Index w)) (o : Record Y w A) : Direction :=
  ∏ i ∈ u, conditional K Y m w ρ p o i

def outside (u : Finset (Index w)) (o : Record Y w A) (x : ↥V → A) : ℝ :=
  joint K Y w o x * ∏ i ∈ uᶜ, marker K Y m w i x

def mixed (u : Finset (Index w)) : Direction :=
  ∑ o, forecast K Y m w ρ p u o * read ρ p V (outside K Y m w u o)

def error (u : Finset (Index w)) (i : Index w) (o : Record Y w A) : Direction :=
  let g := outside K Y m w (insert i u) o
  conditional K Y m w ρ p o i * read ρ p V g -
    read ρ p V (fun x => marker K Y m w i x * g x)

theorem top : mixed K Y m w ρ p univ = (T).prediction ρ p := by
  change _ = ∑ o, read ρ p V (joint K Y w o) * ∏ i, conditional K Y m w ρ p o i
  unfold mixed forecast
  refine sum_congr rfl fun o _ => ?_
  rw [mul_comm]
  have he : outside K Y m w univ o = joint K Y w o := by
    funext x
    simp only [outside,compl_univ,prod_empty,mul_one]
  rw [he]

theorem bottom : mixed K Y m w ρ p ∅ =
    read ρ p V (fun x => ∏ i, marker K Y m w i x) := by
  simp only [mixed,forecast,prod_empty,one_mul,outside,compl_empty,read_sum,
    ← sum_mul,joint_sum,one_mul]

theorem step {u : Finset (Index w)} {i : Index w} (hi : i ∉ u) :
    mixed K Y m w ρ p (insert i u) - mixed K Y m w ρ p u =
      ∑ o, forecast K Y m w ρ p u o * error K Y m w ρ p u i o := by
  have h (o) : outside K Y m w u o =
      fun x => marker K Y m w i x * outside K Y m w (insert i u) o x := by
    funext x
    have hh : (insert i u)ᶜ = (uᶜ).erase i := by ext j; simp
    rw [outside,outside,hh,mul_left_comm (marker K Y m w i x),
      mul_prod_erase (uᶜ) (fun j => marker K Y m w j x) (mem_compl.mpr hi)]
  rw [mixed,mixed,← sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [forecast,prod_insert hi,h,error,mul_sub,mul_comm (conditional K Y m w ρ p o i),mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
