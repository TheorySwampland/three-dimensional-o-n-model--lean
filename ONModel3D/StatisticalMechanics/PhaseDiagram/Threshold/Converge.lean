module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Geometric
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Analysis.SpecificLimits.Basic

/-! Passage from fixed-box convergence to convergence of the full
periodic susceptibility. See continuity/cut.md, lines 115–125, and
os/vector/endpoint.md, first step. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory QuantumFieldTheory.SpinField
open scoped Topology

theorem chi_limit {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ha : Tendsto (fun i => (a i).val) l atTop)
    (hu : Tendsto (fun i => torusState N (t i) (project (a i))) l (𝓝 μ))
    (hs : Summable (spinTwoPoint μ)) {r : ℕ} {θ : ℝ} (ht : 0 ≤ θ) (hd : θ < 1)
    (hc : ∀ᶠ i in l, 0 ≤ t i ∧ ∀ m : ℕ,
      tail N (t i) (a i) (m+(r+1)) ≤ θ * tail N (t i) (a i) m) :
    Tendsto (fun i => chi N (t i) (a i)) l (𝓝 (∑' x, spinTwoPoint μ x)) := by
  let R (k : ℕ) := k * (r+1)
  let C := ((box (r+1)).card : ℝ) / (1-θ)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k (Nat.succ_pos r)) tendsto_id
  have hbox : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  have hsum : Tendsto (fun k => Critical.susceptibility μ (R k)) atTop
      (𝓝 (∑' x, spinTwoPoint μ x)) :=
    (show Tendsto (fun S : Finset Site => ∑ x ∈ S, spinTwoPoint μ x) atTop
      (𝓝 (∑' x, spinTwoPoint μ x)) from hs.hasSum).comp (hbox.comp hR)
  have hlocal (k : ℕ) : Tendsto (fun i =>
      Critical.susceptibility (torusState N (t i) (project (a i))) (R k))
      l (𝓝 (Critical.susceptibility μ (R k))) :=
    ((continuous_local N (R k)).tendsto μ).comp hu
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := (hsum.eventually (lt_mem_nhds hx)).exists
    filter_upwards [hc, eventually_injective ha (box (R k)),
      (hlocal k).eventually (lt_mem_nhds hk)] with i hi hin hx'
    exact lt_of_lt_of_le hx' (local_le N hi.1 (a i) hin)
  · intro x hx
    have htail : Tendsto (fun k : ℕ => θ^k * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht hd).mul_const C
    have hup := hsum.add htail
    rw [add_zero] at hup
    obtain ⟨k,hk⟩ := (hup.eventually (gt_mem_nhds hx)).exists
    filter_upwards [hc, eventually_injective ha (box (R k)),
      ((hlocal k).add_const (θ^k*C)).eventually (gt_mem_nhds hk)] with i hi hin hx'
    rw [chi_eq_add_tail N hi.1 (a i) (R k) hin]
    exact lt_of_le_of_lt (add_le_add le_rfl (tail_geometric N hi.1 (a i) ht hd hi.2 k)) hx'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
