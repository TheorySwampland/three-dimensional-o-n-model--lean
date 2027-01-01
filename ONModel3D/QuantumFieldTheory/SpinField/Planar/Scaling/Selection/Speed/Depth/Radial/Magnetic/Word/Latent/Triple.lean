module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Expense

/-! Record the base, the new private letters and the outer prefix. Each of the four local laws is a marginal of this one experiment. -/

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

def triple (D : Kernel (↥S → A) B) (L : Kernel ((↥S → A) × B) I)
    (R : Kernel ((↥S → A) × B) J) := add D (L.pair R)

def Joint (p : Ω → ℝ) (f : Ω → Sheet N A) (r : Ω → B) (b : Ω → I) (c : Ω → J)
    (q : Letters A) (a : S ⊆ box (2*N)) (D : Kernel (↥S → A) B)
    (L : Kernel ((↥S → A) × B) I) (R : Kernel ((↥S → A) × B) J) :=
  Gate p f (fun y => (r y,b y,c y)) q a (triple D L R)

namespace Joint

variable (h : Joint p f r b c q a D L R)

include h

omit [MeasurableSingletonClass A] in
theorem main : Gate p f (fun y => (r y,b y,c y)) q a (triple D L R) := h

omit [MeasurableSingletonClass A] in
theorem earlier : Gate p f (fun y => (r y,c y)) q a (add D R) := by
  refine h.main.project (u := fun y => (y.1,y.2.2)) (fun _ => rfl) ?_
  intro y g
  simp only [Fintype.sum_prod_type,triple,add,Kernel.pair]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← mul_sum,← sum_mul,L.one,one_mul]

omit [MeasurableSingletonClass A] in
theorem inside : Gate p f (fun y => (r y,b y)) q a (add D L) := by
  refine h.main.project (u := fun y => (y.1,y.2.1)) (fun _ => rfl) ?_
  intro y g
  simp only [Fintype.sum_prod_type,triple,add,Kernel.pair,← sum_mul,← mul_sum,
    R.one,mul_one]

omit [MeasurableSingletonClass A] in
theorem base : Gate p f r q a D := by
  refine h.inside.project (u := Prod.fst) (fun _ => rfl) ?_
  intro y g
  simp only [Fintype.sum_prod_type,add,← sum_mul,← mul_sum,L.one,mul_one]

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
