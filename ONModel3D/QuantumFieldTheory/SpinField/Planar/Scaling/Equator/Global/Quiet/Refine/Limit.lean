module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Transfer
import Mathlib.Tactic.Ring

/-! Keep the common time test while refining. All four terms
have limits on the same sequence, with the same positive mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real MeasureTheory
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop
open Potential (cutoff)

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
    {T : ℝ} {n : ℕ} {t : ℕ → ℝ} {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ}

private theorem refine_test (S : Finset Sweep.Site → ℝ)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2)
    (T : ℝ) (n : ℕ) (s : ℝ) {m k : ℕ} (hm : 0 < m) (hk : k+2 ≤ 12*m) :
    Probe.test ρ T n s (fun R r => twin S (R+r) r m k) =
      Probe.test ρ T n s (fun R r => twin S (R+r) r (2*m) (2*k)) +
      2 * Probe.test ρ T n s (fun R r => twin S (R+r) r (2*m) (2*k+1)) +
      Probe.test ρ T n s (fun R r => twin S (R+r) r (2*m) (2*k+2)) := by
  let F (j : ℕ) (z : ℝ × ℝ) := cutoff T n z.1 *
    twin S (Probe.inner s z + Probe.scale s z) (Probe.scale s z) (2*m) j
  have hi (j : ℕ) (hj : j+2 ≤ 12*(2*m)) : Integrable (F j) (Probe.product ρ T) := by
    have hr := Probe.observed_scale ρ T s
    have hR := Probe.observed_inner hρ T s
    let g (i : ℕ) := Probe.arc S (hR.add hr) hr (i * Loop.arc (2*m))
    have h := (((Observed.const _ 2).mul (g (j+1))).sub (g j)).sub (g (j+2))
    refine (Probe.weighted h n).congr ?_
    filter_upwards [Probe.gap hρ T s] with z hz
    exact congrArg (cutoff T n z.1 * ·) (twin_eq S hz (by omega : 0 < 2*m) hj).symm
  have ha := hi (2*k) (by omega)
  have hb := (hi (2*k+1) (by omega)).const_mul (2:ℝ)
  have hab : Integrable (fun z => F (2*k) z + 2*F (2*k+1) z) (Probe.product ρ T) := ha.add hb
  have hc := hi (2*k+2) (by omega)
  refine Eq.trans ?_ (show
      (∫ z, F (2*k) z + 2*F (2*k+1) z + F (2*k+2) z ∂Probe.product ρ T) = _
    from by rw [integral_add hab hc,integral_add ha hb,integral_const_mul]; rfl)
  refine integral_congr_ae ?_
  filter_upwards [Probe.gap hρ T s] with z hz
  dsimp only [F]
  rw [refine_twin S hz hm hk]
  ring

theorem refine_average (h : Transfer S ρ T n t J K)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2)
    (hm : 0 < Ratio.mass T n) :
    ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k+2 ≤ 12*m →
      (∫ κ, K m k κ ∂ρ.toMeasure) =
        (∫ κ, K (2*m) (2*k) κ ∂ρ.toMeasure) +
        2*(∫ κ, K (2*m) (2*k+1) κ ∂ρ.toMeasure) +
        (∫ κ, K (2*m) (2*k+2) κ ∂ρ.toMeasure) := by
  have hd : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  filter_upwards [h.limit,hd.eventually h.limit] with m h₁ h₂ k hk hu
  have ha := h₂ (2*k) (by omega) (by omega)
  have hb := h₂ (2*k+1) (by omega) (by omega)
  have hc := h₂ (2*k+2) (by omega) (by omega)
  have he := tendsto_nhds_unique (h₁ k hk hu)
    (((ha.add (hb.const_mul 2)).add hc).congr fun i =>
      (refine_test S hρ T n (t i) (by omega : 0 < m) hu).symm)
  apply mul_left_cancel₀ hm.ne'
  exact he.trans (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
