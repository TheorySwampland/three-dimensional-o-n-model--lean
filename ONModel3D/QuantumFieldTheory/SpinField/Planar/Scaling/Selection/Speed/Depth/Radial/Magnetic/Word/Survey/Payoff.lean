module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observation

/-! Test every completed record after fixing one output. The
probability of this output cancels, leaving a bounded function
of that output and the other legs alone. -/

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
variable (u : Finset (Index w)) (i : Index w) (f : Record Y w A → ℝ)

local notation "V" => sites K Y w

def payoff (z : Output Y w A i) (x : ↥V → A) : ℝ :=
  ∑ o : Record Y w A with o i = z,
    (∏ j ∈ univ.erase i, margin K Y w o j x) *
      (∏ j ∈ (insert i u)ᶜ, marker K Y m w j x) * f o

theorem payoff_mul (z : Output Y w A i) (x : ↥V → A) :
    singleDraw K Y w i z x * payoff K Y m w u i f z x =
    ∑ o : Record Y w A with o i = z, outside K Y m w (insert i u) o x * f o := by
  rw [payoff,mul_sum]
  refine sum_congr rfl fun o ho => ?_
  rw [← (mem_filter.mp ho).2,← mul_assoc,← mul_assoc,outside,joint,
    ← mul_prod_erase _ _ (mem_univ i)]
  rfl

theorem single_slice (z : Output Y w A i) (x : ↥V → A) :
    ∑ o : Record Y w A with o i = z, joint K Y w o x = singleDraw K Y w i z x := by
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,sum_filter]
    using single_test K Y w x i (fun y => if y = z then 1 else 0)

theorem payoff_le (hm : ∀ c x, |m c x| ≤ 1) (hf : ∀ o, |f o| ≤ 1)
    (z : Output Y w A i) (x : ↥V → A) : |payoff K Y m w u i f z x| ≤ 1 := by
  have hp : 0 < singleDraw K Y w i z x := (draw K Y w i x).positive z
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,← abs_of_pos hp,← abs_mul,payoff_mul,abs_of_pos hp,
    ← single_slice K Y w i z x]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun o _ => ?_)
  rw [outside,abs_mul,abs_mul,abs_of_pos (joint_pos ..),Finset.abs_prod]
  exact (mul_le_of_le_one_right ((mul_nonneg (joint_pos ..).le (prod_nonneg fun _ _ => abs_nonneg _))) (hf o)).trans
    (mul_le_of_le_one_right (joint_pos ..).le
      (prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hm _ _))

theorem payoff_eq (z : Output Y w A i) {x y : ↥V → A}
    (hg : ∀ j, j ≠ i → draw K Y w j x = draw K Y w j y)
    (hm : ∀ j, j ≠ i → marker K Y m w j x = marker K Y m w j y) :
    payoff K Y m w u i f z x = payoff K Y m w u i f z y := by
  unfold payoff
  refine sum_congr rfl fun o _ => congrArg (· * f o) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun j hj => by rw [margin,margin,hg j (mem_erase.mp hj).1]
  exact prod_congr rfl fun j hj => hm j fun he =>
    (mem_compl.mp hj) (mem_insert.mpr (.inl he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
