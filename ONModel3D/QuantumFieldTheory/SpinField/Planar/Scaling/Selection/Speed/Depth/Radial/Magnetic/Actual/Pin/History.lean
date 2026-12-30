module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.State
import Mathlib.Tactic.Abel

/-! For a finite recurrence keep the left endpoint contribution
separate from the perturbation of the delay matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Finset Meet.Green Meet.Resolvent

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}

theorem history (h : Right M) (F : E →L[ℝ] H) (R : H →L[ℝ] E)
    (f : Source X E n) (j : ℤ) (hj : j ∈ interval n) (k : ℕ) (hk : (k : ℤ) ≤ j+n) :
    state M F n j f =
      (remainder T F R ^ k) (state M F n (j-k) f) +
      ∑ l ∈ range k, (remainder T F R ^ l) (F (coeff M F R n (j-1-l) f)) := by
  have hu := member.mp hj
  induction k with
  | zero => simp
  | succ k ih =>
    have he : j-(k:ℤ)-1 ∈ interval n := member.mpr (by omega)
    have ha := advance h F R f he
    rw [sub_add_cancel] at ha
    rw [ih (by omega),ha,map_add,sum_range_succ,pow_succ,
      show j-((k+1:ℕ):ℤ) = j-(k:ℤ)-1 by omega,
      show j-1-(k:ℤ) = j-(k:ℤ)-1 by omega]
    change _ + _ + _ = (remainder T F R ^ k)
      (remainder T F R (state M F n (j-(k:ℤ)-1) f)) + _
    abel

def adjust (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C)
    (F : E →L[ℝ] H) (R : H →L[ℝ] E) (W : ℤ → ℕ → E →L[ℝ] E) (n : ℕ) :
    Source X E n →L[ℝ] Source X E n :=
  (ContinuousLinearMap.fst ℝ X _).prod (ContinuousLinearMap.pi fun j =>
    input X E n j.val + ∑ l ∈ range (j.val+n).toNat,
      (kernel T F R l - W j.val l).comp (coeff M F R n (j.val-1-l)))

theorem adjust_apply (f : Source X E n) (j : ↥(interval n)) :
    (adjust M F R W n f).2 j =
      f.2 j + ∑ l ∈ range (j.val+n).toNat,
        (kernel T F R l - W j.val l) (coeff M F R n (j.val-1-l) f) := by
  change input X E n j.val f + (∑ l ∈ range (j.val+n).toNat,
    (kernel T F R l - W j.val l).comp (coeff M F R n (j.val-1-l))) f = _
  rw [input_mem f j.property,_root_.sum_apply]
  rfl

theorem recurrence (h : Right M) (F : E →L[ℝ] H) (R : H →L[ℝ] E)
    (W : ℤ → ℕ → E →L[ℝ] E) (f : Source X E n) (j : ↥(interval n)) :
    coeff M F R n j.val f -
      ∑ l ∈ range (j.val+n).toNat, W j.val l (coeff M F R n (j.val-1-l) f) =
      (adjust M F R W n f).2 j +
        R ((remainder T F R ^ (j.val+n).toNat) (state M F n (-(n:ℤ)) f)) := by
  have hj := member.mp j.property
  have hh := history h F R f j.val j.property (j.val+n).toNat (by omega)
  rw [show j.val-((j.val+n).toNat:ℤ) = -(n:ℤ) by omega] at hh
  rw [adjust_apply,coeff_apply,input_mem f j.property,hh,map_add,map_sum]
  simp only [_root_.sub_apply,sum_sub_distrib,kernel,ContinuousLinearMap.comp_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
