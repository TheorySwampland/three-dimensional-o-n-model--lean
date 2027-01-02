module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Slope

/-! Recover the analytic coefficient from the same accumulating real samples as the moving frozen observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow Filter
open Acceleration.Support (Fiber Space point)
open Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {v r : ℝ} {V : Finset Site}
    {l : Filter ℝ} [l.NeBot] {f : ℂ → ℂ} {g : ℝ → ℝ} {b : ℝ}

set_option maxHeartbeats 800000

theorem axis_coeff_one (hl : l ≤ 𝓝[≠] 0) (hf : AnalyticAt ℂ f 0)
    (hg : HasDerivAt g b 0) (he : ∀ᶠ t : ℝ in l, f t = ↑(g t)) :
    coeff f 1 = (b : ℂ) := by
  have h₁ := hf.continuousAt.tendsto.comp
    ((Acceleration.Order.real_tendsto.mono_left hl).mono_right nhdsWithin_le_nhds)
  have h₂ := (Complex.continuous_ofReal.continuousAt.comp hg.continuousAt).tendsto.mono_left
    (hl.trans nhdsWithin_le_nhds)
  have h₀ : f 0 = (g 0 : ℂ) := tendsto_nhds_unique (h₁.congr' he) h₂
  have hr : Tendsto (fun t : ℝ => (g t - g 0)/t) l (𝓝 b) := by
    simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      hg.tendsto_slope_zero.mono_left hl
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have ha := Interior.Leading.slope hl hf.differentiableAt.hasDerivAt
  rw [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  refine tendsto_nhds_unique (ha.congr' ?_) ht
  filter_upwards [he] with t h
  change (f t - f 0) / t = ↑((g t - g 0)/t)
  rw [h,h₀,Complex.ofReal_div,Complex.ofReal_sub]

variable {x : ∀ i : ↥V, ℝ → Space G v r {i.val}} {R : ℝ → Table.Map (Frozen G v r V)}

theorem frozen_velocity (hl : l ≤ 𝓝[≠] 0) (hf : AnalyticAt ℂ f 0)
    (hx : ∀ i, DifferentiableAt ℝ (x i) 0) (hR : DifferentiableAt ℝ R 0)
    (hw : ∀ᶠ t : ℝ in l, f t = ↑(N.eval _ (frozen (fun i => x i t)) (R t)))
    (χ : Wide) (U : ∀ i : ↥V, Table.Map (Fiber G v r {i.val}))
    (he : ∀ i w, N.eval _ (frozen (Function.update (fun j => x j 0) i (point χ w))) (R 0) =
      Slot.price G χ.val w.val * U i w) :
    coeff f 1 = ↑((∑ i : ↥V, N.eval _ (deriv (x i) 0) (U i)) +
      N.eval _ (frozen (fun i => x i 0)) (deriv R 0)) :=
  axis_coeff_one hl hf (measured_deriv hx hR χ U he) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
