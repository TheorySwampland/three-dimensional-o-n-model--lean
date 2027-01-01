module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Row

/-! Every marginal of a compatible record is again compatible with the same fine sheet. -/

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

def outcome (q : Letters A) (F : Kernel (↥S → A) I) (i : I) :=
  ∑ y, entries q S y * F.mass y i

theorem Gate.push (h : Gate p f b q a F) : Push p (outcome q F) b := by
  intro g
  rw [h.read]
  simp only [outcome,average,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [MeasurableSingletonClass A] in
theorem Gate.project (h : Gate p f b q a F) {u : I → J} (hc : ∀ y, c y = u (b y))
    (he : ∀ y, Push (F.mass y) (G.mass y) u) :
    Gate p f c q a G := by
  intro g
  have hu := h (fun y => g (y.1,u y.2))
  simp_rw [hc]
  refine hu.trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [Kernel.law,Kernel.along,Function.comp_apply,mul_assoc,← mul_sum]
  exact congrArg (entries q _ y * ·) (he (crop a y) (fun i => g (y,i)))

omit [MeasurableSingletonClass A] in
theorem row_map {Ω I J : Type} [Fintype Ω] {p : Ω → ℝ}
    {b : Ω → I} {a : Ω → J} {F : Ω → Direction}
    {f : Ω → Sheet N A} {q : Letters A} {V : Reference.Expansion ℕ A X}
    (he : ∀ y z, a y = a z ↔ b y = b z)
    (h : Screen.Row p b F f q V s x k δ) :
    Screen.Row p a F f q V s x k δ := by
  refine ⟨fun y z hy => h.onKey y z ((he y z).mp hy),?_⟩
  exact fun d hd g hg => h.comparison d hd g (fun y z hy => hg y z ((he y z).mpr hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
