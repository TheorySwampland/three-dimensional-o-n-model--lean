module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Project

/-! Adjoin any private readout whose probabilities depend only on the fine input and the current base record. -/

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

def add (D : Kernel (↥S → A) B) (E : Kernel ((↥S → A) × B) I) :
    Kernel (↥S → A) (B × I) where
  mass y o := D.mass y o.1 * E.mass (y,o.1) o.2
  nonneg y o := mul_nonneg (D.nonneg ..) (E.nonneg ..)
  one y := by simp only [Fintype.sum_prod_type,← mul_sum,E.one,mul_one,D.one]

omit [MeasurableSingletonClass A] in
theorem Gate.add (h : Gate p f r q a D)
    (E : Kernel ((↥S → A) × B) I) {L : Kernel Ω I}
    (he : ∀ y, L.mass y = E.mass (crop a (f y),r y)) :
    Gate (L.law p) (f ∘ Prod.fst) (fun y => (r y.1,y.2)) q a (Latent.add D E) := by
  intro g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hu := h (fun x => ∑ i, E.mass (crop a x.1,x.2) i * g (x.1,x.2,i))
  simp only [Fintype.sum_prod_type,Kernel.law,Kernel.along,Function.comp_apply,mul_assoc,mul_sum] at hu
  simpa only [Fintype.sum_prod_type,Kernel.law,Kernel.along,Latent.add,Function.comp_apply,
    mul_assoc,mul_sum,he] using hu

def independent (D : Kernel (↥S → A) B) (E : Kernel (↥S → A) I) :=
  add D (E.along Prod.fst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
