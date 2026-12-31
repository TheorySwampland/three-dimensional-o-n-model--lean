module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity

/-! A correction reads the centered singleton activity separately at
each child. Its finite coefficients need only be bounded for the
chosen channel and box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

open Filter Finset Reference Carrier
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Precision.Activity (residue size size_residue sum_residue)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ}

abbrev Children (A E : Type) (m : ℕ) := ↥(box m) → A → E

structure Adjustment (A E : Type) [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m r : ℕ) where
  read : ↥(box m) → Word A m → A → (A → E) →L[ℝ] ℝ
  inner : ∀ x v, Inner r (fun w a => read x w a v)
  zero : ∀ x w v, ∑ a, v a = 0 → ∑ a, read x w a v = 0

namespace Adjustment

variable (R : Adjustment A E m r) (p : Law A) (d : Children A E m)

def change (w : Word A m) (a : A) := ∑ x, R.read x w a (residue p (d x))

theorem change_inner : Inner r (R.change p d) := by
  intro w w' h a
  exact sum_congr rfl fun x _ => R.inner x _ w w' h a

theorem change_zero (w : Word A m) : ∑ a, R.change p d w a = 0 := by
  unfold change
  rw [sum_comm]
  exact sum_eq_zero fun x _ => R.zero x w _ (sum_residue p _)

def fee := (Fintype.card ↥(box m):ℝ) * (‖R.read‖ * 2)

theorem fee_nonneg : 0 ≤ R.fee := by unfold fee; positivity

theorem bound {z : ℝ} (hz : 0 ≤ z) (hd : ∀ x, size (d x) ≤ z) (w : Word A m) (a : A) :
    |R.change p d w a| ≤ R.fee * z := by
  have hu (x : ↥(box m)) : ‖residue p (d x)‖ ≤ 2*z := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_
    exact (single_le_sum (f := fun c => ‖residue p (d x) c‖) (fun _ _ => norm_nonneg _)
      (mem_univ b)).trans ((size_residue p _).trans (mul_le_mul_of_nonneg_left (hd x)
        (by norm_num)))
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (s := univ) (fun x _ =>
    ((R.read x w a).le_opNorm_of_le (hu x)).trans
      (mul_le_mul_of_nonneg_right (show ‖R.read x w a‖ ≤ ‖R.read‖ from
        (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans (norm_le_pi_norm _ x)))
        (by positivity)))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,fee,mul_assoc,mul_assoc]

theorem limit {ι : Type*} {l : Filter ι} (d' : ι → Children A E m)
    (hd : ∀ x (L : (A → E) →L[ℝ] ℝ), Tendsto (fun j => L (d' j x)) l (𝓝 (L (d x))))
    (w : Word A m) (a : A) :
    Tendsto (fun j => R.change p (d' j) w a) l (𝓝 (R.change p d w a)) := by
  let totalMap : (A → E) →L[ℝ] E := ∑ a, ContinuousLinearMap.proj a
  let V : (A → E) →L[ℝ] (A → E) := 1 - ContinuousLinearMap.pi fun a => p.mass a • totalMap
  have he (v : A → E) : V v = residue p v := by
    funext b
    change v b - p.mass b • totalMap v = _
    unfold totalMap
    rw [residue,_root_.sum_apply]
    rfl
  unfold change
  simp only [← he]
  exact tendsto_finsetSum _ fun x _ => hd x ((R.read x w a).comp V)

end Adjustment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
end
