module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import Mathlib.Tactic.Abel

/-! Exchange the ordinary dipole against the six-point reading. The
direction of comparison is the one used before (4) in dormant/signal.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Bridge
open Bridge.Switch
open XY (evaluation fourier point re)
open scoped Topology

local macro "collect_labels" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

variable {β : ℝ} [IsBoundaryPhase β]

private theorem finite_six_upper {I E : Type} [Fintype I] [Fintype E]
    (g : Bridge.Graph I E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y a b : I) :
    fourier g.charge J (evaluation x ^ 2 / evaluation y ^ 2 * (evaluation a / evaluation b)) *
      fourier g.charge J (evaluation x / evaluation y) ≤
    fourier g.charge J (evaluation x ^ 2 / evaluation y ^ 2) *
      fourier g.charge J (evaluation x * evaluation a / (evaluation y * evaluation b)) +
    fourier g.charge J (evaluation y * evaluation b / evaluation x ^ 2) *
      fourier g.charge J (evaluation y ^ 2 / (evaluation x * evaluation a)) := by
  let p := evaluation x ^ 2 / evaluation y ^ 2 * (evaluation a / evaluation b)
  let r := evaluation x / evaluation y
  have hs := fourier_switch g hJ p r x a y b (by unfold p r; collect_labels)
  have h₁ : p * evaluation y / evaluation x =
      evaluation x * evaluation a / (evaluation y * evaluation b) := by unfold p; collect_labels
  have h₂ : r * evaluation x / evaluation y = evaluation x ^ 2 / evaluation y ^ 2 := by
    unfold r
    collect_labels
  have h₃ : p * evaluation b / evaluation x =
      (evaluation y ^ 2 / (evaluation x * evaluation a))⁻¹ := by unfold p; collect_labels
  have h₄ : r * evaluation x / evaluation b =
      (evaluation y * evaluation b / evaluation x ^ 2)⁻¹ := by unfold r; collect_labels
  rw [h₁,h₂,h₃,h₄,XY.Current.fourier_inv,XY.Current.fourier_inv,
    mul_comm (fourier _ _ (evaluation x * evaluation a / (evaluation y * evaluation b))),
    mul_comm (fourier _ _ (evaluation y ^ 2 / (evaluation x * evaluation a)))] at hs
  exact hs

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ

theorem six_upper (b x y : Site) :
    six β b x y * G (x-y) ≤ Charge.kernel μ (x-y) * fourPoint μ x 0 y b +
      fourPoint μ x x y b * fourPoint μ y y x 0 := by
  have hν := Threshold.free_boundary (β := β)
  have ht := (Threshold.state_of_free hν).stationary
  have hb := (Threshold.beta_pos (β := β)).le
  rw [← Charge.integral_kernel hν x y, ← integral_spin_inner_eq ht y x,
    fourPoint_swap μ x x y b]
  simp only [six, sixReading, fourPoint, div_pow, ← sq]
  have he (σ : SpinConfiguration 2) :
      inner ℝ (σ y).val (σ x).val = re (point (σ x) / point (σ y)) := by
    rw [real_inner_comm,XY.inner_eq]
  simp only [he]
  refine le_of_tendsto_of_tendsto ((tendsto_real hb ?_).mul (tendsto_real hb ?_))
    (((tendsto_real hb ?_).mul (tendsto_real hb ?_)).add
      ((tendsto_real hb ?_).mul (tendsto_real hb ?_))) ?_
  all_goals try fun_prop
  filter_upwards [eventually_subset_box {0,b,x,y}] with n hn
  have h := finite_six_upper (freeGraph hb (box n)) (freeGraph hb (box n)).nonneg
    ⟨x,hn (by simp)⟩ ⟨y,hn (by simp)⟩ ⟨0,hn (by simp)⟩ ⟨b,hn (by simp)⟩
  simp only [freeGraph_real,charge_div_apply,ContinuousMonoidHom.mul_apply,
    ContinuousMonoidHom.pow_apply,evaluation_apply] at h
  exact h

theorem fourPoint_translate (a b x y z : Site) :
    fourPoint μ (a+z) (b+z) (x+z) (y+z) = fourPoint μ a b x y := by
  let H (σ : SpinConfiguration 2) :=
    re (point (σ a) * point (σ b) / (point (σ x) * point (σ y)))
  have hh : Continuous H := by unfold H; apply XY.continuous_re.comp; fun_prop
  have h := integral_translate z μ hh
  rw [(translationInvariant_iff _).mp (XY.freeState_stationary Threshold.beta_pos.le) z] at h
  simpa only [H,shift,fourPoint,add_comm z] using h.symm

theorem fourPoint_center (x a b : Site) :
    fourPoint μ x x a b = fourPoint μ 0 0 (a-x) (b-x) := by
  simpa only [add_neg_cancel,← sub_eq_add_neg] using (fourPoint_translate x x a b (-x)).symm

theorem fourPoint_shift_visit (x y b : Site) :
    fourPoint μ x x y b = Arm.visitMoment μ (x-y) (b-y) := by
  have h := fourPoint_translate (β := β) x x y b (-y)
  rw [← h,add_neg_cancel]
  simp only [fourPoint,Arm.visitMoment,sq,sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
