module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Center

/-! Remove all artificial labels simultaneously in every coefficient moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset PowerSeries WordJet
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Cross (Push)
open Magnetic.Word.Random (Kernel)
open Meet.Reading (project)
open scoped Classical

variable {A X I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} {U : ℤ → Reference.Expansion ℕ A X}
    {s d k N : ℕ} {n : ℤ} {x : X}

open Magnetic.Word.Survey (Sheet innerSheet push_project)
open Magnetic.Word.Screen (On Tied)
variable {Ω : Type} [Fintype Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Ω → Sheet N A} {b : Ω → I} {q : Letters A} {p : Ω → ℝ}
    {F : Kernel (↥S → A) I} {a : S ⊆ box (2*N)} {d₀ : I → Direction} {δ : ℝ}


variable {J : Type} [Fintype J] {c : Ω → J}
    {G : Kernel (↥S → A) J}

variable {B : Type} [Fintype B] {r : Ω → B} {D : Kernel (↥S → A) B}

variable {L : Kernel ((↥S → A) × B) I} {R : Kernel ((↥S → A) × B) J}

open UniqueCFT.Report (Law)
variable {Z : Type} [Fintype Z]

variable (v : Law Z) (D : Kernel (↥S → A) B) (F : Kernel (↥S → A) I) (G : Kernel (↥S → A) J)
local notation "W" => stage D (F.along Prod.fst) (G.along Prod.fst)
local notation "V" => stage (noisy v D) (F.along Prod.fst) (G.along Prod.fst)
local notation "P" => triple D (F.along Prod.fst) (G.along Prod.fst)
local notation "Q" => triple (noisy v D) (F.along Prod.fst) (G.along Prod.fst)

omit [MeasurableSingletonClass A] in
theorem cancel (q : Letters A) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (n : ℤ) (x : X) (k p : ℕ) :
    ∑ a, outcome q Q a * |coeff k ((V U s n x a).defect 0)|^p =
      ∑ a, outcome q P a * |coeff k ((W U s n x a).defect 0)|^p := by
  rw [noise_outcome]
  simp only [Fintype.sum_prod_type,Cross.noise,noise_defect,mul_assoc,← mul_sum]
  rw [← sum_mul,v.total,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
