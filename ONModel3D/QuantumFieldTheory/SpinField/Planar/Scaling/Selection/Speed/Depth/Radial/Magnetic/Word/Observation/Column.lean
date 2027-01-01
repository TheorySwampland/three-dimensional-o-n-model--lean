module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Comparison

/-! Express the signed discrepancy of every private record on its input cylinder and lift it exactly through any larger input projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)

def tested (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ)
    (p : Letters A) (x : X) (k : ℕ) (F : Kernel (↥S → A) I) :=
  Profile.Panel.tested U s i p x univ (fun a y => F.mass y a) k

def column (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ)
    (p : Letters A) (x : X) (k : ℕ) (S : Finset Site) (y : ↥S → A) :=
  entries p S y - ∑ d ∈ range (k+1), U i S y s d (fun _ => x)

theorem tested_eq :
    tested U s i p x k F =
      ∑ a, |outcome p F a - WordJet.read k (evaluate U s i x F a)| := rfl

theorem expanded :
    tested U s i p x k F = ∑ a, |∑ y, F.mass y a * column U s i p x k S y| := by
  rw [tested_eq]
  simp only [column,WordJet.read,Toll.evaluate_eq,mul_sub,mul_sum,
    sum_sub_distrib,outcome]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := range (k+1))]
  exact congrArg abs (congrArg₂ (· - ·) (sum_congr rfl fun _ _ => mul_comm ..) rfl)

variable [MeasurableSingletonClass A]

theorem lift (hc : Consistent U) (h : S ⊆ T) (f : (↥S → A) → ℝ) :
    (∑ y, f y * column U s i p x k S y) =
      ∑ z, f (project h z) * column U s i p x k T z := by
  simp only [column,mul_sub,mul_sum,sum_sub_distrib]
  congr 1
  · rw [show (∑ y, f y * entries p S y) = ∑ y, entries p S y * f y from
      sum_congr rfl fun _ _ => mul_comm ..,← Survey.push_project p h f]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun d _ => hc s i d x h f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
