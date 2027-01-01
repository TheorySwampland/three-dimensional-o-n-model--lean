module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Zeroth

/-! Keep costs for all included degrees separate before summing
the real truncation norm. No additional exponent is charged to
the number of letters. -/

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


open Real WordJet

variable {D : ℕ → ℝ} {B L ε : ℝ}

theorem moment (hB : 1 ≤ B) (hL : 0 ≤ L) (hD : ∀ i, 1 ≤ D i)
    (he : 0 < ε) (k : ℕ) :
    ∃ H ≥ (1:ℝ), ∀ (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site)
      (m : Fin 2 → A → ℝ) (w : List Signal.Mark) (s : σ) (n : ℤ)
      (q : Letters A) (x : X) (J : ℕ), w.length ≤ J →
      let F₀ := panel K Y m w
      let g := Profile.test U s n (S := sites K Y w)
      base ∘ g = mean q F₀.sites → F₀.Positive (mean q F₀.sites) →
      Subword F₀.atoms (fun o => mean q F₀.sites (F₀.joint o)) F₀.legs
        (F₀.score (mean q F₀.sites)) (2*B) →
      (∀ i ∈ range (k+1),
        Paid K Y m w U s n q x i (Profile.degree i*(4*i)) (D i * exp (ε*J))) →
      testNorm k 1 (F₀.series g x) ≤ H * exp (ε*J) * allowance B L^(w.length+1) := by
  have h₂ : 1 ≤ 2*B := by linarith
  choose H hH hm using fun i => coefficient (b := b) U h₂ (hD i) he i
  refine ⟨1 + ∑ i ∈ range (k+1), H i,
    le_add_of_nonneg_right (sum_nonneg fun i _ => zero_le_one.trans (hH i)),?_⟩
  intro K Y m w s n q x J hl F₀ g h₀ hp hs h
  have hh : 2*(2*B) ≤ allowance B L := by unfold allowance; nlinarith
  have ha : 0 ≤ allowance B L := by linarith
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (exp_pos _).le) (pow_nonneg ha _))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i hi => (hm i K Y m w s n q x J hl h₀ hp hs.absolute (h i hi)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hh _)
    (mul_nonneg (zero_le_one.trans (hH i)) (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
