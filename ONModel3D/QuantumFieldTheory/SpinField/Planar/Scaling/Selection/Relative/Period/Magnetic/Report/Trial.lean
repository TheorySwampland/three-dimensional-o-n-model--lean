module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Contract
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Test the scalar observation on a real affine segment. The
allowed error in the full map is chosen after fixing that segment
and the bound for the principal part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {a r M K δ ε : ℝ}

structure Trial (L : E →L[ℝ] ℝ) (a : ℝ) where
  base : E
  direction : E
  center : L base = a
  unit : L direction = 1

def domain (L : E →L[ℝ] ℝ) (a r M : ℝ) := {x : E | ‖x‖ ≤ M ∧ |L x - a| ≤ r}

theorem domain_closed (L : E →L[ℝ] ℝ) (a r M : ℝ) : IsClosed (domain L a r M) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (L.continuous.sub continuous_const).abs continuous_const)

theorem domain_mem {x : E} (hx : ‖x‖ < M) (hl : |L x - a| < r) :
    domain L a r M ∈ 𝓝 x := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx),
    (L.continuous.continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds hl)]
    with _ h₁ h₂ using ⟨le_of_lt h₁,le_of_lt h₂⟩

namespace Trial

variable (T : Trial L a)

def line (s : ℝ) := T.base + (s-a) • T.direction

theorem value (s : ℝ) : L (T.line s) = s := by
  rw [line,map_add,map_smul,T.center,T.unit,smul_eq_mul,mul_one,add_sub_cancel]

theorem start : T.line a = T.base := by rw [line,sub_self,zero_smul,add_zero]

theorem distance (s t : ℝ) : ‖T.line s - T.line t‖ = |s-t| * ‖T.direction‖ := by
  rw [line,line,add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs]

def radius (r K : ℝ) := ‖T.base‖ + r * ‖T.direction‖ + (K+1)

theorem large (hr : 0 ≤ r) (K : ℝ) : K+1 ≤ T.radius r K :=
  le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)))

theorem covers (hK : 0 ≤ K) {s : ℝ} (hs : |s-a| ≤ r) : ‖T.line s‖ ≤ T.radius r K := by
  refine (norm_add_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem base_mem (hr : 0 < r) (hK : 0 ≤ K) : T.base ∈ domain L a r (T.radius r K) := by
  have h : |a-a| ≤ r := by simpa using hr.le
  exact ⟨T.start ▸ T.covers hK h,by rwa [T.center]⟩

structure Tolerance (r K δ ε : ℝ) : Prop where
  pos : 0 < ε
  scalar : ε*K ≤ 1/8
  norm : δ < 1
  center : ‖L‖ * δ < r/8
  slope : ‖L‖ * δ * ‖T.direction‖ ≤ 1/8
  error : (‖L‖+ε)*δ ≤ ε/2

theorem tolerance (hr : 0 < r) (hK : 0 ≤ K) :
    ∃ ε > (0:ℝ), ∀ᶠ δ in 𝓝 (0:ℝ), T.Tolerance r K δ ε := by
  let ε := (1/8)/(K+1)
  have he : 0 < ε := by unfold ε; positivity
  have hk : ε*K ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hl (C D : ℝ) (hd : 0 < D) : ∀ᶠ d in 𝓝 (0:ℝ), C*d < D :=
    (continuousAt_const.mul continuousAt_id).eventually
      (gt_mem_nhds (show C*(0:ℝ) < D by rwa [mul_zero]))
  refine ⟨ε,he,?_⟩
  filter_upwards [gt_mem_nhds zero_lt_one,hl ‖L‖ (r/8) (by positivity),
    hl (‖L‖ * ‖T.direction‖) (1/8) (by norm_num),hl (‖L‖+ε) (ε/2) (by positivity)]
    with δ h₁ h₂ h₃ h₄
  exact ⟨he,hk,h₁,h₂,by rw [mul_right_comm]; exact h₃.le,h₄.le⟩

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
