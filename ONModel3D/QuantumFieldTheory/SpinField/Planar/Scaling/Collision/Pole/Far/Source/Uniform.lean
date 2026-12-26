module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! At a fixed remote radius, estimate the whole unit ball on a single
event of the splitting ultrafilter. The limiting value of a trial may
depend on the moving choice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter
open Cloud (Stage cluster)
open NonGaussian.Harmonic.Spatial (point)
open List (replicate)
open scoped Topology

theorem source_of_trial {ν : State} {z : UnitFn} {Δ r R ε c : ℝ} {k : ℕ}
    {F : (Stage → Site) → ℝ} (hr : 2 ≤ r) (hR : |c| ≤ R) (hε : 0 < ε)
    (hl : ∀ {p}, Moving p → Tendsto (trial ν z Δ k r p) (cluster : Filter Stage) (𝓝 (F p)))
    (hf : ∀ {p}, Moving p → |F p - c| ≤ ε/2) :
    Source ν z Δ (1/4) R 1 ε (r/2) (k+4) (replicate k tip) (replicate (k+1) (remote r)) c := by
  have hu : ∀ᶠ a in (cluster : Filter Stage), ∀ i : Site, ‖point a.2 i‖ ≤ 1 →
      |trial ν z Δ k r (fun _ => i) a - c| ≤ ε := by
    refine Cloud.eventual_uniform (S := fun a => {i : Site | ‖point a.2 i‖ ≤ 1})
      (H := fun a i => |trial ν z Δ k r (fun _ => i) a - c| ≤ ε) ?_
    intro p hp
    filter_upwards [Metric.tendsto_nhds.mp (hl hp) _ (half_pos hε)] with a ha
    rw [Real.dist_eq] at ha
    exact (abs_sub_le _ (F p) _).trans ((add_le_add ha.le (hf hp)).trans_eq (add_halves _))
  exact ((far_admits k le_rfl hr).exterior.and hu).mono fun _ ha => ⟨ha.1,hR,ha.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
