module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed finite test its terminal cost may depend on the support. Only its product with the incoming rate must vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed

open Finset Filter Reference Carrier MeasureTheory
open Shield.Frontier.Letter (Register)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation (Tilt Positive Approximates)
open Real (exp)
open scoped Classical Topology

set_option maxHeartbeats 1100000

variable {X : Type} {L n k : ℕ} {R : Register X} {B C η δ x z : ℝ}

theorem error (h : Layer B L n (schedule C δ) 0 R x z)
    (hs : ∑ i ∈ range n, (R.stops i).card ≤ k)
    (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hc : 2*L*C*η ≤ 1) (hu : (k:ℝ)*δ ≤ η) :
    |x-z| ≤ B*δ*((k:ℝ)*exp 1/η) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hy : 1 ≤ η/(k*δ) := (one_le_div (mul_pos hk' hδ)).mpr hu
  have he := (h.launch hk hC hδ hη hc hs).error hy hB
  have ht := scheduled n hk hC hδ hη hc
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hy)
  refine (he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hB)).trans_eq ?_
  field_simp

variable {b : ℝ} {M : ℕ} {p : ℕ → ℝ} {q : ℝ}

theorem convergence (hb : 1 < b) (hM : 0 < M) (hk : 0 < k)
    (hC : 0 ≤ C) (hη : 0 < η) (hc : 2*L*C*η ≤ 1)
    (h : ∃ Z : ℕ → ℝ, Tendsto (fun i => Z i * ((b^M)⁻¹)^i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 0 ≤ Z i ∧ ∃ x z : ℕ → ℝ,
        Tendsto x atTop (𝓝 (p i)) ∧ Tendsto z atTop (𝓝 q) ∧
        ∀ᶠ j in atTop, ∃ n : ℕ, ∃ R : Register X,
          (∑ l ∈ range n, (R.stops l).card) ≤ k ∧
          Layer (Z i) L n (schedule C (((b^M)⁻¹)^i)) 0 R (x j) (z j)) :
    Tendsto p atTop (𝓝 q) := by
  obtain ⟨Z,hZ,h⟩ := h
  have hpow := one_lt_pow₀ hb hM.ne'
  have hp := zero_lt_one.trans hpow
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hpow)).const_mul (k:ℝ)
  rw [mul_zero] at hsmall
  have hd := hZ.mul_const ((k:ℝ)*exp 1/η)
  rw [zero_mul] at hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,hsmall.eventually_le_const hη,hd.eventually_lt_const hε] with i hi hu hv
  obtain ⟨hB,x,z,hx,hz,hl⟩ := hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (hx.sub hz).abs ?_) hv
  filter_upwards [hl] with j hj
  obtain ⟨n,R,hs,ht⟩ := hj
  exact error ht hs hk hB hC (pow_pos (inv_pos.mpr hp) i) hη hc hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed
end
