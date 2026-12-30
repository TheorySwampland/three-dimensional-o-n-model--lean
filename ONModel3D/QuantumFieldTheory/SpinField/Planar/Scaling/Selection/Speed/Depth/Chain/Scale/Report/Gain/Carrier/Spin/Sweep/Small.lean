module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert vanishing after every normalization above the error
scale into a uniform estimate with an arbitrary relative error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter
open scoped Topology

variable {σ X : Type*} [NormedAddCommGroup X] {l : Filter σ}
    {x ρ : σ → ℝ} {Y : σ → X} {B : ℝ}

theorem small_of_normalized (hB : 0 < B) (hx : ∀ᶠ s in l, 0 ≤ x s) (hρ : ∀ᶠ s in l, 0 < ρ s)
    (h : ∀ U : Ultrafilter σ, (U:Filter σ) ≤ l → ∀ A : σ → ℝ,
      (∀ᶠ s in (U:Filter σ), 0 < A s ∧ B*(x s + ρ s) ≤ A s) →
      Tendsto (fun s => ρ s / A s) (U:Filter σ) (𝓝 0) →
      Tendsto (fun s => ‖Y s‖ / A s) (U:Filter σ) (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ‖Y s‖ ≤ ε*x s+C*ρ s := by
  by_contra hneg
  push Not at hneg
  let A (s) := (B+1)*(x s+ρ s+‖Y s‖)
  let G := l ⊓ principal {s | ε*x s < ‖Y s‖}
  have hA : ∀ᶠ s in l, 0 < A s ∧ B*(x s+ρ s) ≤ A s ∧ ‖Y s‖ ≤ A s := by
    filter_upwards [hx,hρ] with s hs hr
    have hm : 0 ≤ x s + ρ s := add_nonneg hs hr.le
    unfold A
    refine ⟨by positivity,mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right (norm_nonneg _)) hm (by positivity),?_⟩
    exact (le_add_of_nonneg_left hm).trans (le_mul_of_one_le_left
      (add_nonneg hm (norm_nonneg _)) (le_add_of_nonneg_left hB.le))
  have hcluster : MapClusterPt 0 G fun s => ρ s/A s := by
    refine mapClusterPt_iff_frequently.mpr fun S hS => ?_
    obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hS
    refine frequently_inf_principal.mpr ?_
    refine ((hneg a⁻¹ (inv_pos.mpr ha)).and_eventually
      (hx.and (hρ.and hA))).mono fun s hs => ?_
    obtain ⟨hb,hx',hr,hu,_,hy⟩ := hs
    have he : 0 ≤ ε*x s := mul_nonneg hε.le hx'
    have hp : 0 ≤ a⁻¹*ρ s := mul_nonneg (inv_nonneg.mpr ha.le) hr.le
    refine ⟨(le_add_of_nonneg_right hp).trans_lt hb,ha' ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hr.le hu.le),div_lt_iff₀ hu]
    exact (inv_mul_lt_iff₀ ha).mp (((le_add_of_nonneg_left he).trans_lt hb).trans_le hy)
  obtain ⟨U,hU,hρ'⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hl : (U:Filter σ) ≤ l := hU.trans inf_le_left
  have hu := hA.filter_mono hl
  have hy := h U hl A (hu.mono fun _ ha => ⟨ha.1,ha.2.1⟩) hρ'
  have hsmall : Tendsto (fun s => x s/A s) (U:Filter σ) (𝓝 0) := by
    have ht := hy.const_mul ε⁻¹
    rw [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hx.filter_mono hl,hu] with s hs ha using div_nonneg hs ha.1.le
    have hv : ∀ᶠ s in (U:Filter σ), ε*x s < ‖Y s‖ := hU.trans inf_le_right (mem_principal_self _)
    filter_upwards [hv,hu] with s hs ha
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_inv_mul_iff₀ hε |>.mpr hs.le) ha.1.le
  have ht := ((hsmall.add hρ').add hy).const_mul (B+1)
  rw [add_zero,add_zero,mul_zero] at ht
  refine one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_))
  filter_upwards [hu] with s hs
  rw [← add_div,← add_div,← mul_div_assoc]
  exact div_self hs.1.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
