module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Initial

/-! Independent positive noise cancels from a normalized density, even on a null event. -/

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

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem test_mul (a : ℝ) (g : (↥S → A) → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (n : ℤ) (x : X) :
    test U s n (fun y => a * g y) x = C a * test U s n g x := by
  simp only [test,map_mul,mul_assoc,mul_sum]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem base_mul (a : ℝ) (g : (↥S → A) → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (n : ℤ) :
    base (test U s n (fun y => a * g y)) = a * base (test U s n g) := by
  rw [base,test_mul,coeff_C_mul]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem unit_mul {a : ℝ} (ha : 0 < a) (g : (↥S → A) → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X) :
    unitSeries (test U s n (fun y => a * g y)) x =
      unitSeries (test U s n g) x := by
  rw [unitSeries,unitSeries,base_mul,test_mul]
  simp only [mul_eq_zero,ha.ne',false_or]
  split
  · rfl
  rw [mul_inv,← mul_assoc,← map_mul,mul_right_comm,inv_mul_cancel₀ ha.ne',one_mul]

def noisy (v : Law Z) (D : Kernel (↥S → A) B) : Kernel (↥S → A) (Z × B) :=
  Kernel.pair ⟨fun _ => v.mass,fun _ i => (v.positive i).le,fun _ => v.total⟩ D

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem noise_density (v : Law Z) (D : Kernel (↥S → A) B)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X) (z : Z) (y : B) :
    density (noisy v D) U s n x (z,y) = density D U s n x y :=
  unit_mul (v.positive z) (fun t => D.mass t y) U s n x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
