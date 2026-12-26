module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
import Mathlib.MeasureTheory.Integral.Prod

/-! At zero dose the physical coefficients factor into two ordinary
single-layer coefficients. The off-diagonal blocks vanish because an
isolated positive leg cannot be paired in a single copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels labels_cons labels_nil)

variable {I E : Type}

/-- Keep each occurrence in its original layer. -/
def tags (b : Bool) (p : List (Bool × I)) : List I :=
  (p.filter fun i => i.1 == b).map Prod.snd

theorem spin_product (s : Sample I) (p : List (Bool × I)) :
    (p.map (spin s)).prod =
      ((labels (tags true p) s.1 * labels (tags false p) s.2 : Circle) : ℂ) := by
  induction p with
  | nil => simp [tags]
  | cons i p ih =>
    rw [List.map_cons,List.prod_cons,ih]
    rcases i with ⟨(_|_),i⟩
    · rw [show tags true ((false,i)::p) = tags true p by simp [tags],
        show tags false ((false,i)::p) = i :: tags false p by simp [tags]]
      change (s.2 i : ℂ) * _ =
        ((labels (tags true p) s.1 * (s.2 i * labels (tags false p) s.2) : Circle) : ℂ)
      rw [mul_left_comm _ (s.2 i),Circle.coe_mul (s.2 i)]
    · rw [show tags true ((true,i)::p) = i :: tags true p by simp [tags],
        show tags false ((true,i)::p) = tags false p by simp [tags]]
      change (s.1 i : ℂ) * _ =
        ((s.1 i * labels (tags true p) s.1 * labels (tags false p) s.2 : Circle) : ℂ)
      rw [mul_assoc,Circle.coe_mul (s.1 i)]

theorem word_spin (s : Sample I) (p n : List (Bool × I)) :
    word (spin s) p n =
      XY.re ((labels (tags true p) / labels (tags true n)) s.1 *
        (labels (tags false p) / labels (tags false n)) s.2) := by
  rw [word,spin_product,spin_product,← Circle.coe_inv_eq_conj,← Circle.coe_mul,
    ← div_eq_mul_inv,← div_mul_div_comm]
  rfl

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem mean_character (P Q : XY.Charge I) :
    mean g (fun s => XY.re (P s.1 * Q s.2)) =
      XY.fourier g.charge g.coupling P * XY.fourier g.charge g.coupling Q := by
  let F := XY.combined g.charge g.coupling P Q
  have hF : Integrable F ((XY.product I).prod (XY.product I)) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ s, F s ∂(XY.product I).prod (XY.product I)) / vacuum g 1 ^ 2 = _
  rw [integral_prod _ hF,XY.integral_combined,XY.fourier,XY.fourier,div_mul_div_comm,
    vacuum, Graph.weaken_one,sq]

theorem physical_zero (p n : List (Bool × I)) :
    physical g 0 p n =
      XY.fourier g.charge g.coupling (labels (tags true p) / labels (tags true n)) *
      XY.fourier g.charge g.coupling (labels (tags false p) / labels (tags false n)) := by
  simp only [physical,tilt_zero,mul_one,word_spin,mean_character]

theorem fourier_single (i : I) : XY.fourier g.charge g.coupling (XY.evaluation i) = 0 := by
  have h := Arm.fourier_leg g g.nonneg (XY.evaluation i) 1 i [] [] (by simp)
  rw [XY.fourier_one,mul_one,Arm.legSum_nil] at h
  exact le_antisymm h (XY.fourier_nonneg _ g.nonneg _)

theorem physical_zero_pair (i j : Bool × I) :
    physical g 0 [i] [j] = if i.1 = j.1 then response g 1 i.2 j.2 else 0 := by
  rw [physical_zero]
  rcases i with ⟨(_|_),i⟩ <;> rcases j with ⟨(_|_),j⟩ <;>
    simp [tags,XY.fourier_one,fourier_single]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
