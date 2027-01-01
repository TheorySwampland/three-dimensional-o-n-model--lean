module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Order

/-! Recover one coefficient of the derivative defect from a finite collection of displaced solutions at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract weight weight_power)
open Word.Arm (Sampling)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {D d i n N J k : ℕ}

def evaluate (P : ℕ → E → F) (x : E) (N : ℕ) (y : ℝ) :=
  ∑ i : Fin N, (y^8)^(i.val+1) • P i.val x

def difference (P : ℕ → E → F) (W : ℕ → E → F) (x ξ : E) (N J : ℕ) (y : ℝ) :=
  evaluate P (x+y^J • ξ) N y - (evaluate P x N y + y^J • evaluate W x N y)

theorem difference_eq (P W : ℕ → E → F) (x ξ : E) (N J : ℕ) (y : ℝ) :
    difference P W x ξ N J y = ∑ i : Fin N, change (P i.val) (W i.val x) x ξ i.val J y := by
  simp only [difference,evaluate,smul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [change,smul_sub,smul_add,smul_comm (y^J)]

theorem zero (P W : ℕ → E → F) (x ξ : E) (N J : ℕ) :
    difference P W x ξ N J 0 = 0 := by
  simp [difference_eq,change]

theorem total (P W : ℕ → E → F) (h : ∀ i < N, Form (i+1) (P i))
    (x ξ : E) (hn : n < N) (hJ : 8*(n+1) < J) (y : ℝ) :
    extract (degree N J) (index J n) (fun c => difference P W x ξ N J (c*y)) =
      y^index J n • (slope (n+1) (P n) x ξ - W n x) := by
  simp_rw [difference_eq]
  rw [extract_total]
  let a : Fin N := ⟨n,hn⟩
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [isolate (h a.val a.isLt) _ _ _ a.isLt hJ,ite_eq_left (show a.val = n from rfl)]
  intro i _ hi
  rw [isolate (h i.val i.isLt) _ _ _ i.isLt hJ,ite_eq_right (fun he => hi (Fin.ext he))]

theorem first_order (P W : ℕ → E → F) (h : ∀ i < N, Form (i+1) (P i))
    (x ξ : E) (hn : n < N) (hJ : 8*(n+1) < J) {y : ℝ} (hy : 0 < y) :
    slope (n+1) (P n) x ξ - W n x =
      (y^index J n)⁻¹ • ∑ i ∈ range (degree N J+1),
        Actual.Update.Power.weight (degree N J) (index J n) i • difference P W x ξ N J (i*y) := by
  change _ = _ • extract (degree N J) (index J n) (fun c => difference P W x ξ N J (c*y))
  rw [total P W h x ξ hn hJ,inv_smul_smul₀ (pow_pos hy _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
