module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Project

/-! The true initial and all projected rows share the same moment budget, independently of the cardinality of the observation alphabet. -/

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

open Magnetic.Word.Survey (sparseCost)
variable {M : ℝ}

omit [MeasurableSingletonClass A] in
theorem value (hu : Reads (entries q S) U s n)
    (F : Kernel (↥S → A) I) (i : I) :
    base (test U s n (fun y => F.mass y i)) = outcome q F i := hu _

omit [MeasurableSingletonClass A] in
theorem outcome_nonneg (q : Letters A) (F : Kernel (↥S → A) I) (i : I) :
    0 ≤ outcome q F i :=
  sum_nonneg fun _ _ => mul_nonneg MeasureTheory.measureReal_nonneg (F.nonneg ..)

omit [MeasurableSingletonClass A] in
theorem size (hu : Reads (entries q S) U s n)
    (h : sparseCost F.mass U s n x k d ≤ M) :
    Shield.size univ (outcome q F) k d (density F U s n x) ≤ M := by
  refine le_trans ?_ h
  refine sum_le_sum fun i _ => ?_
  change _ ≤ base (test U s n (fun y => F.mass y i)) *
    (1 + testNorm k 1 (density F U s n x i))^d
  rw [value hu]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _)
    (le_add_of_nonneg_left zero_le_one) d) (outcome_nonneg q F i)

theorem Gate.expense (h : Gate p f b q a F) (hu : Reads (entries q S) U s n)
    (he : sparseCost F.mass U s n x k d ≤ M) :
    Shield.size univ p k d (density F U s n x ∘ b) ≤ M :=
  (h.push (fun i => testNorm k 1 (density F U s n x i)^d)).trans_le (size hu he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
