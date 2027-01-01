module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation
import Mathlib.Tactic.Abel

/-! Expand the actual update along a real direction, separating the affine terms from the quadratic tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract extract_sum recover)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {d : ℕ} {P : E → F}

def slope (d : ℕ) (P : E → F) (x v : E) := extract d 1 (fun t => P (x+t • v))

theorem line (h : Form d P) (x v : E) :
    ∃ (r : (Fin d → Bool) → ℕ) (L : (Fin d → Bool) → F), (∀ i, r i ≤ d) ∧
      ∀ t : ℝ, P (x+t • v) = ∑ i, t^r i • L i := by
  let w (i : Bool) := if i then v else x
  let a (i : Bool) : ℕ := if i then 1 else 0
  obtain ⟨L,hL⟩ := h.expand w a
  refine ⟨fun u => ∑ j, a (u j),L,fun u => ?_,fun t => ?_⟩
  · refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro j _
      simp only [a]
      split <;> omega
    simp
  rw [← hL]
  simp [w,a,add_comm]

theorem slope_smul (h : Form d P) (x v : E) (a : ℝ) :
    slope d P x (a • v) = a • slope d P x v := by
  obtain ⟨r,L,hr,hL⟩ := line h x v
  have ht (t : ℝ) : P (x+t • a • v) = ∑ i, t^r i • (a^r i • L i) := by
    rw [smul_smul,hL]
    simp only [mul_pow,smul_smul]
  rw [slope,slope,funext ht,funext hL,extract_sum hr,extract_sum hr,smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,pow_one]

def remainder (d : ℕ) (P : E → F) (x v : E) (t : ℝ) :=
  ∑ j ∈ range (d+1) \ range 2, t^(j-2) • extract d j (fun u => P (x+u • v))

theorem second (hd : 1 ≤ d) (h : Form d P) (x v : E) (t : ℝ) :
    P (x+t • v) = P x + t • slope d P x v + t^2 • remainder d P x v t := by
  obtain ⟨r,L,hr,hL⟩ := line h x v
  let f (t : ℝ) := P (x+t • v)
  have h₀ : extract d 0 f = P x := by
    have h₁ := hL 0
    rw [zero_smul,add_zero] at h₁
    rw [show f = _ from funext hL,extract_sum hr,h₁,sum_filter]
    exact sum_congr rfl fun j _ => by
      by_cases hj : r j = 0
      · simp [hj]
      simp [hj,zero_pow hj]
  change f t = _
  rw [recover (f := f) hr L hL t]
  rw [← sum_sdiff (range_mono (show 2 ≤ d+1 by omega)),Finset.sum_range_succ,
    sum_range_one,pow_zero,one_smul,h₀,pow_one,add_comm (∑ _ ∈ _ \ _, _)]
  rw [slope,remainder,smul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)
  rw [smul_smul,← pow_add,Nat.add_sub_of_le hj']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
