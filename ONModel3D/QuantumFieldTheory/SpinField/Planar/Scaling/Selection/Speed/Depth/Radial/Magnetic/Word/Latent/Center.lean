module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Noise

/-! Independent center noise leaves the entire recorded step unchanged. -/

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

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem noise_side (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (z : Z) (y : B) (i : I) :
    density (add (noisy v D) (F.along Prod.fst)) U s n x ((z,y),i) =
      density (add D (F.along Prod.fst)) U s n x (y,i) := by
  simp only [density,add,Kernel.along,Function.comp_apply,noisy,Kernel.pair,mul_assoc]
  exact unit_mul (v.positive z) _ U s n x

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem noise_joint (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (z : Z) (y : B) (i : I) (j : J) :
    density Q U s n x ((z,y),i,j) = density P U s n x (y,i,j) := by
  simp only [density,triple,add,Kernel.along,Function.comp_apply,noisy,Kernel.pair,mul_assoc]
  exact unit_mul (v.positive z) _ U s n x

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem noise_defect (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (z : Z) (y : B) (i : I) (j : J) :
    (V U s n x ((z,y),i,j)).defect 0 = (W U s n x (y,i,j)).defect 0 := by
  simp only [Thread.Chain.defect,stage,noise_joint,noise_side,noise_density]

omit [MeasurableSingletonClass A] in
theorem noise_outcome (q : Letters A) :
    outcome q Q = Cross.noise v (outcome q P) := by
  funext a
  rcases a with ⟨⟨z,y⟩,i,j⟩
  simp only [outcome,triple,add,Kernel.along,Function.comp_apply,noisy,Kernel.pair,
    Cross.noise,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
