module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two private predictions of the same source can be exchanged at measured cost whenever both are tested on their own record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

theorem mono (h : n ≤ k) (r : ℝ) (v : Direction) :
    testNorm n r v ≤ testNorm k r v := by
  simp only [testNorm,radius_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (by positivity))

theorem fare_mono (h : n ≤ k) (Q : Model Ω) (P : Kernel Ω I)
    (r : ℝ) (f : I → Direction) : Q.fare P n r f ≤ Q.fare P k r f :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mono h r (f i)) (Q.charge_nonneg P i)

theorem fare_le (Q : Model Ω) (P : Kernel Ω I) (h : ∀ i, testNorm k r (f i) ≤ M) :
    Q.fare P k r f ≤ M := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Q.charge_nonneg P i)).trans_eq ?_
  rw [← sum_mul,Q.charge_total,one_mul]

def Matches (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (r : ℝ)
    (f : I → Direction) (X : (I → Direction) → Direction) (ε : ℝ) : Prop :=
  ∀ a : I → Direction, (∀ i, testNorm k r (a i) ≤ 1) →
    testNorm k r (X a - Q.law (report P (f*a))) ≤ ε

theorem difference_mean (Q : Model Ω) (P : Kernel Ω I) (f g a : I → Direction) :
    Q.law (report P (fun i => (f-g) i * a i)) =
      Q.law (report P (f*a)) - Q.law (report P (g*a)) := by
  simp only [Model.law,report,Pi.sub_apply,Pi.mul_apply,sub_mul,mul_sub,sum_sub_distrib]

theorem Matches.close {X : (I → Direction) → Direction}
    (h₁ : Matches Q P k r f X (η*M)) (h₂ : Matches Q P k r g X (η*(3*M)))
    (hs : Q.Faithful P k r (tolerance k) η) (hM : 0 ≤ M)
    (hf : ∀ i, testNorm k r (f i) ≤ M) (hg : ∀ i, testNorm k r (g i) ≤ 3*M)
    (hn : n ≤ k) :
    Q.fare P n r (f-g) ≤ 16*((k:ℝ)+1)*η*M := by
  have hv (i) : testNorm k r ((f-g) i) ≤ 4*M := by
    rw [Pi.sub_apply]
    exact (map_sub_le_add ..).trans ((add_le_add (hf i) (hg i)).trans_eq (by ring))
  have hh (a : I → ℝ) (ha : ∀ i, |a i| = 1) :
      testNorm k r (Q.law (report P (fun i => (f-g) i * C (a i)))) ≤ η*(3*M)+η*M := by
    let b := fun i => C (a i)
    have hb (i) : testNorm k r (b i) ≤ 1 := by
      unfold b
      rw [← mul_one (C (a i)),test_scale,ha,test_one,one_mul]
    have hu := (map_sub_le_add ..).trans (add_le_add (h₂ b hb) (h₁ b hb))
    rw [sub_sub_sub_cancel_left] at hu
    rw [difference_mean Q P f g b]
    exact hu
  exact (fare_mono hn Q P r _).trans
    ((detect hs (by positivity) hv hh).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
