module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both low and high coordinates use the same depth weight.
The allowed low-coordinate error is smaller by the fixed slack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

structure Close (ρ θ ε : ℝ) (x y : State E U) : Prop where
  start : ‖x.v - y.v‖ ≤ ε
  low : ∀ j, ‖x.low j - y.low j‖ ≤ ρ * (ε * θ^j)
  high : ∀ j, ‖x.high j - y.high j‖ ≤ ε * θ^j

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
theorem Close.symm (h : Close ρ θ ε x y) : Close ρ θ ε y x := by
  refine ⟨by rw [norm_sub_rev]; exact h.start,fun j => ?_,fun j => ?_⟩
  · rw [norm_sub_rev]; exact h.low j
  rw [norm_sub_rev]; exact h.high j

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
theorem Close.add (h : Close ρ θ ε x y) (h' : Close ρ θ δ y z) : Close ρ θ (ε+δ) x z := by
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ y.v _).trans (add_le_add h.start h'.start),
    fun j => ?_,fun j => ?_⟩
  · rw [add_mul,mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (y.low j) _).trans (add_le_add (h.low j) (h'.low j))
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (y.high j) _).trans (add_le_add (h.high j) (h'.high j))

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
theorem Close.mono (h : Close ρ θ ε x y) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hd : ε ≤ δ) :
    Close ρ θ δ x y :=
  ⟨h.start.trans hd,fun j => (h.low j).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (pow_nonneg hθ j)) hρ),
    fun j => (h.high j).trans (mul_le_mul_of_nonneg_right hd (pow_nonneg hθ j))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
theorem Close.refl (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (he : 0 ≤ ε) : Close ρ θ ε x x :=
  ⟨by simpa using he,fun _ => by rw [sub_self,norm_zero]; positivity,
    fun _ => by rw [sub_self,norm_zero]; positivity⟩

variable (h : Budget M C b D γ) (hd : d.Bounds C b D γ)
local notation "σ" => slack b D γ
local notation "τ" => rate b D γ
include h hd

theorem field_close (hc : Close σ τ ε x y) (j : ℕ) :
    ‖d.field x j - d.field y j‖ ≤ 2 * (ε * τ^j) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hc.start
  rw [Data.field,Data.field,add_sub_add_comm,← map_sub,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hc.high j))
  refine ((d.S j).le_opNorm _).trans
    ((mul_le_mul (hd.insert j) (hc.low j) (norm_nonneg _) h.nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg he (pow_nonneg h.rate_pos.le _)) h.small

theorem field_small (hc : Close σ τ ε x 0) (hr : 2*ε ≤ r) (j : ℕ) :
    ‖d.field x j‖ ≤ r := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hc.start
  have hh := field_close h hd hc j
  rw [d.field_zero,sub_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he
    (pow_le_one₀ h.rate_pos.le h.short)) (by norm_num : (0:ℝ) ≤ 2)).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
