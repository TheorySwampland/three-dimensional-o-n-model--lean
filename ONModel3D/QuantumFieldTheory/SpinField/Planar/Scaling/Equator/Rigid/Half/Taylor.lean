module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second-order quotient at the center of the strip diameter.
The closed-interval continuation needs two derivatives only at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Filter Set
open scoped Topology

def remainder (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.update (fun x => (f x - f 0 - x * deriv f 0) / x^2) 0 (deriv (deriv f) 0 / 2)

theorem remainder_eq (f : ℝ → ℝ) (x : ℝ) :
    x ^ 2 * remainder f x = f x - f 0 - x * deriv f 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [remainder, Function.update_of_ne hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

theorem remainder_continuous {f : ℝ → ℝ} {A : Set ℝ} (hc : ContinuousOn f A)
    (hd : ContDiffAt ℝ 2 f 0) : ContinuousOn (remainder f) A := by
  rw [remainder, continuousOn_update_iff]
  refine ⟨?_, fun _ => ?_⟩
  · exact (((hc.mono sdiff_subset).sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const)).div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 hx.2)
  have hh : DifferentiableAt ℝ (deriv f) 0 :=
    (hd.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hv : Tendsto (fun x => (deriv f x - deriv f 0) / (2 * x)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv f) 0 / 2)) := by
    refine (hh.hasDerivAt.tendsto_slope_zero.div_const 2).congr fun x => ?_
    rw [zero_add, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have hr : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt (fun t => f t - f 0 - t * deriv f 0)
      (deriv f x - deriv f 0) x := by
    filter_upwards [(hd.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx
    simpa only [one_mul] using!
      (((hx.differentiableAt (by norm_num)).hasDerivAt.sub_const (f 0)).sub
        ((hasDerivAt_id' x).mul_const (deriv f 0)))
  have hs (x : ℝ) : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
    simpa using! hasDerivAt_pow 2 x
  have hn : Tendsto (fun t => f t - f 0 - t * deriv f 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := ((hd.continuousAt.sub_const (f 0)).sub
      (continuousAt_id.mul_const (deriv f 0))).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa only [id_eq, sub_self, zero_mul, sub_zero] using! h
  have hz : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0)).pow 2)
  exact (HasDerivAt.lhopital_zero_nhdsNE hr (Eventually.of_forall hs)
    (eventually_mem_nhdsWithin.mono fun _ hx => mul_ne_zero two_ne_zero hx) hn hz hv).mono_left
      (nhdsWithin_mono _ (fun _ hx => hx.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
