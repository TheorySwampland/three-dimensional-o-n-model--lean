module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Prediction

/-! Taking an individual record out of the full table is exact for
arbitrary test functions on that record. Other factors disappear by
normalization before the average over the input cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open Density (ChannelBound mass)

abbrev Output (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (A : Type)
    (i : Index w) := ↥(Y (w.get i)).2 → A

def singleDraw (i : Index w) (z : Output Y w A i) (x : ↥(sites K Y w) → A) :=
  (draw K Y w i x).mass z

theorem channel : ChannelBound (joint K Y w) :=
  ⟨fun o x => (joint_pos K Y w o x).le,joint_sum K Y w⟩

theorem single_channel (i : Index w) : ChannelBound (singleDraw K Y w i) :=
  ⟨fun z x => ((draw K Y w i x).positive z).le,fun x => (draw K Y w i x).total⟩

theorem single_test (x : ↥(sites K Y w) → A) (i : Index w) (f : Output Y w A i → ℝ) :
    ∑ o, joint K Y w o x * f (o i) = ∑ z, singleDraw K Y w i z x * f z := by
  let g : ∀ j, Output Y w A j → ℝ := fun j z => if h : j = i then f (h ▸ z) else 1
  let F := fun j z => singleDraw K Y w j z x * g j z
  calc
    _ = ∑ o : Record Y w A, ∏ j, F j (o j) := by
      refine sum_congr rfl fun o _ => ?_
      dsimp only [F]
      rw [prod_mul_distrib]
      have hg : (∏ j, g j (o j)) = f (o i) := by
        rw [Fintype.prod_eq_single i (fun j h => by simp [g,h])]
        simp [g]
      rw [hg]
      rfl
    _ = ∏ j, ∑ z, F j z := (Fintype.prod_sum F).symm
    _ = _ := by
      rw [Fintype.prod_eq_single i (fun j h => by
        simp only [F,g,dite_eq_right h,mul_one]; exact (single_channel K Y w j).total x)]
      simp [F,g]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSingletonClass A] in
theorem single_mass (p : Letters A) (i : Index w) (f : Output Y w A i → ℝ) :
    ∑ o, mass (joint K Y w) p o * f (o i) = ∑ z, mass (singleDraw K Y w i) p z * f z := by
  simp only [mass,sum_mul,mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [← mul_sum,single_test]

open Critical Letter.Packet.Field

variable [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} (v : Model Q Δ n A)

theorem joint_positive (o : Record Y w A) : 0 < mass (joint v.K Y w) v.q o :=
  sum_pos (fun x _ => mul_pos (Meet.Reading.Reverse.positive v.fixed _ x)
    (joint_pos v.K Y w o x)) univ_nonempty

theorem single_positive (i : Index w) (z : Output Y w A i) :
    0 < mass (singleDraw v.K Y w i) v.q z :=
  sum_pos (fun x _ => mul_pos (Meet.Reading.Reverse.positive v.fixed _ x)
    ((draw v.K Y w i x).positive z)) univ_nonempty

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
