module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Orbit
import Mathlib.Tactic.Positivity

/-! The scalar trial contract supplies a convergent analytic
trajectory for any seed in its real domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter Report
open scoped Topology

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ} {g : E → E} {b y : E}

theorem powers (h : Contract g s L ε) (hy : y ∈ s) (hf : g y = y)
    {T : E →L[ℝ] E} (hd : HasFDerivAt g T y) :
    Summable fun n : ℕ => ‖T^n‖ := by
  have he := h.pos
  have hi : s ∈ 𝓝 y := hf ▸ h.inside y hy
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg (T^n)) (fun n => ?_)
    (summable_geometric_two.mul_left ((‖L‖+ε)/ε))
  refine (hd.iterate hf n).le_of_lip' (by positivity) ?_
  filter_upwards [hi] with x hx using h.decay hx hy n

theorem limit (h : Contract g s L ε) (hb : b ∈ s) (hy : y ∈ s) (hf : g y = y) :
    Tendsto (fun k => g^[k] b) atTop (𝓝 y) := by
  have ht := (summable_geometric_two.mul_left ((‖L‖+ε)/ε)).tendsto_atTop_zero.mul_const ‖b-y‖
  rw [zero_mul] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht)
  simpa only [Function.iterate_fixed hf] using h.decay hb hy n

def run (f : Z × E → E) (b : E) (k : ℕ) (z : Z) := (fun y => f (z,y))^[k] b

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem run_zero (f : Z × E → E) (b : E) (z : Z) : run f b 0 z = b := rfl

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem run_next (f : Z × E → E) (b : E) (k : ℕ) (z : Z) :
    run f b (k+1) z = f (z,run f b k z) := Function.iterate_succ_apply' _ _ _

theorem trajectory {f : Z × E → E} {a : Z → E}
    (h : Contract (fun x => f (0,x)) s L ε)
    (hf : ∀ x, AnalyticAt ℝ f (0,x)) (ha : AnalyticAt ℝ a 0)
    (he : a =ᶠ[𝓝 0] fun z => f (z,a z)) (hb : b ∈ s) (hy : a 0 ∈ s) :
    Orbit f (run f b) a := by
  have ht : f (0,a 0) = a 0 := he.eq_of_nhds.symm
  refine ⟨fun k => ?_,fun k => hf _,fun k => .of_forall (run_next f b k),ha,hf _,he,
    limit h hb hy ht,powers h hy ht (fiber_deriv (hf _))⟩
  induction k with
  | zero => exact analyticAt_const
  | succ k ih =>
    rw [show run f b (k+1) = _ from funext (run_next f b k)]
    exact (hf (run f b k 0)).comp_of_eq (analyticAt_id.prod ih) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
