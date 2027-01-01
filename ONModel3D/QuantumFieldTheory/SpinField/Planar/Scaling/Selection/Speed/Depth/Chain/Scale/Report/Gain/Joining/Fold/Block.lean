module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Conjugate
import Mathlib.Tactic.Positivity

/-! The derivative of one long step acts on the source slot of
every row. Keep the entire sequence in a single Banach space so that
the multiplier of the drift will be uniform in the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

theorem right_bound (A : W) (v : Y) (n : ℕ) :
    ‖(v n).comp A‖ ≤ ‖A‖ * ‖v‖ := by
  rw [mul_comm]
  exact ((v n).opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right
    (v.norm_apply n) (norm_nonneg _))

def right : W →L[ℝ] Y →L[ℝ] Y :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : W) (v : Y) => Flow.Seq.of (fun n => (v n).comp A)
      (‖A‖ * ‖v‖) (right_bound A v))
      (fun A B v => by ext1 n; exact ContinuousLinearMap.comp_add _ _ _)
      (fun c A v => by ext1 n; exact ContinuousLinearMap.comp_smul _ _ _)
      (fun A v u => by ext1 n; exact ContinuousLinearMap.add_comp _ _ _)
      (fun c A v => by ext1 n; exact ContinuousLinearMap.smul_comp _ _ _)) 1 fun A v => by
    rw [one_mul]
    exact Flow.Seq.norm_of (by positivity) (right_bound A v)

theorem right_apply (A : W) (v : Y) (n : ℕ) : right A v n = (v n).comp A := rfl

theorem right_one : right (K := K) (1:W) = ContinuousLinearMap.id ℝ Y := by
  ext1 v
  ext1 n
  rfl

def equation (k : ℕ) (A : W) : Y →L[ℝ] Y :=
  right ((1+A)^k) - delay

private theorem analytic_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : W →L[ℝ] E) (D : E) (k : ℕ) :
    AnalyticAt ℝ (fun A : W => L ((1+A)^k) - D) 0 := by
  have h : AnalyticAt ℝ (fun A : W => (1+A)^k) 0 :=
    (analyticAt_const.add analyticAt_id).pow k
  exact ((L.analyticAt _).comp h).sub analyticAt_const

theorem analytic_equation (k : ℕ) :
    AnalyticAt ℝ (equation (X := X) (K := K) k) 0 :=
  analytic_affine (X := X) (E := Y →L[ℝ] Y) (right (K := K) (X := X)) (delay (E := C)) k

private theorem unit_delay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    IsUnit (ContinuousLinearMap.id ℝ (Flow.Seq E) - delay) :=
  isUnit_one_sub_of_norm_lt_one (x := delay (E := E))
    (delay_norm.trans_lt (by norm_num))

private theorem nearby_unit {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → E →L[ℝ] E} (hf : AnalyticAt ℝ f 0) (h : IsUnit (f 0)) :
    ∀ᶠ A in 𝓝 0, IsUnit (f A) :=
  hf.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds h)

variable [CompleteSpace K]

theorem equation_zero (k : ℕ) : IsUnit (equation (X := X) (K := K) k 0) := by
  rw [equation,add_zero,one_pow,right_one]
  exact unit_delay

theorem near_unit (k : ℕ) :
    ∀ᶠ A : W in 𝓝 0, IsUnit (equation (K := K) k A) :=
  nearby_unit (analytic_equation k) (equation_zero k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
