module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Adjustment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analyticity of each marked correction and its pointwise power bound on arbitrary small circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {s t : Finset I} {w : I → ℝ}
    {rank : I → ℕ} {a : ℂ → I → ℂ} {u : ℂ}

theorem analytic (h : G.Small (a u) w s) (rank : I → ℕ) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, AnalyticAt ℂ (fun z => a z i) u) :
    AnalyticAt ℂ (fun z => correction G rank (a z) t) u := by
  have he : AnalyticAt ℂ (fun z => difference (value G rank (a z)) t) u := by
    refine analyticAt_fun_sum _ fun v hv => analyticAt_const.mul ?_
    have hs := (mem_powerset.mp hv).trans ht
    exact Logarithm.analytic rank (h.restrict hs) fun i hi => ha i (hs hi)
  exact he.neg.cexp'.sub analyticAt_const

variable {A : I → ℝ} {d : I → ℕ} {R : ℝ}

theorem scaled_reserve {b : I → ℂ} (h : G.Small (fun i => 2*A i) w s)
    (hr : 0 < R) (h₁ : R ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ A i * R^(d i)) :
    Reserve G b (fun i => R⁻¹^(d i)) w s := by
  refine ⟨fun i => one_le_pow₀ (one_le_inv₀ hr |>.mpr h₁),h.mono fun i hi => ?_⟩
  have he : 0 ≤ 2*R⁻¹^d i*‖b i‖ := by positivity
  rw [Real.norm_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left (hb i hi) (by positivity : 0 ≤ 2*R⁻¹^d i)).trans ?_
  rw [inv_pow,mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]
  exact le_abs_self _

theorem on_circle {b : I → ℂ} (h : G.Small (fun i => 2*A i) w s)
    (hr : 0 < R) (h₁ : R ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ A i * R^(d i))
    (hu : Set.InjOn rank ↑s) (ht : t ⊆ s) (hn : t.Nonempty) :
    ‖correction G rank b t‖ ≤ 2 * R^(∑ i ∈ t, d i) := by
  obtain ⟨i,hi⟩ := hn
  have hs := scaled_reserve h hr h₁ hb
  have he : t ∈ Mayer.roots s i := Mayer.mem_roots.mpr ⟨ht,hi⟩
  let r (j : I) := R⁻¹ ^ d j
  have hf : Mayer.weight r t * ‖difference (value G rank b) t‖ ≤ 1 := by
    refine le_trans ?_ ((hs.root hu (ht hi)).trans (price_one _))
    exact single_le_sum (f := fun v => Mayer.weight r v * ‖difference (value G rank b) v‖)
      (fun v _ => mul_nonneg (Mayer.nonnegative hs.unit v) (norm_nonneg _)) he
  rw [Mayer.weight,show r = (fun j => R⁻¹ ^ d j) from rfl,prod_pow_eq_pow_sum,inv_pow,
    inv_mul_le_iff₀ (by positivity),mul_one] at hf
  exact (hs.correction_le hu he).trans (mul_le_mul_of_nonneg_left hf zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
