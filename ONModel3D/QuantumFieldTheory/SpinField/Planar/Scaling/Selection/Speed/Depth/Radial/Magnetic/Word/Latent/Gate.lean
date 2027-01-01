module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice

/-! Express the full fine carrier law by its kernel on the original finite cylinder. -/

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

local notation "Z" => box (4*N)

def crop (a : S ⊆ box (2*N)) (y : Sheet N A) := project a (innerSheet N y)

def Gate (p : Ω → ℝ) (f : Ω → Sheet N A) (b : Ω → I) (q : Letters A)
    (a : S ⊆ box (2*N)) (F : Kernel (↥S → A) I) : Prop :=
  Push p ((F.along (crop a)).law (entries q Z)) (fun y => (f y,b y))

omit [MeasurableSingletonClass A] in
theorem Gate.fixed (h : Gate p f b q a F) (g : I → ℝ) (w : Sheet N A → ℝ) :
    (∑ y, p y * (g (b y) * w (f y))) =
      ∑ y, entries q Z y * average F g (crop a y) * w y := by
  have ht := h (fun y => g y.2 * w y.1)
  refine ht.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [average,Kernel.law,Kernel.along,Function.comp_apply,mul_sum,sum_mul,mul_assoc]

theorem crop_push (a : S ⊆ box (2*N)) (q : Letters A) :
    Push (entries q (box (4*N))) (entries q S) (crop a) :=
  push_project q (a.trans (Critical.Cut.box_subset (by omega : 2*N ≤ 4*N)))

theorem Gate.read (h : Gate p f b q a F) (g : I → ℝ) :
    (∑ y, p y * g (b y)) = ∑ y, entries q S y * average F g y := by
  have ht := h.fixed g (fun _ => 1)
  simp only [mul_one] at ht
  exact ht.trans (crop_push a q (average F g))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
