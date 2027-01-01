module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Moving
import Mathlib.Tactic.Positivity

/-! Apply the physical derivative limit to the transported
sensor, uniformly in moving sites, angles and curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set Stress.Fixed Motion
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame kernel kernel_smooth kernel_compact)
open Critical NonGaussian
open Source.Lattice (Window)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d s t h : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {a l x r τ σ : ℕ → ℝ} {φ : ℝ → ℝ}
    {w : ℕ → Window}

theorem separated (hr : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2) (hd : Scaled u F d)
    (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)
    (hv : ∀ᶠ i in u, l i ≤ (w i).u) (hv' : Tendsto (fun i => (w i).u) u (𝓝 0))
    (hw : ∀ᶠ i in u, l i ≤ (w i).v) (hw' : Tendsto (fun i => (w i).v) u (𝓝 0))
    (hf : Tendsto (fun i => (w i).f) u atTop)
    (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (hh : 0 < h) :
    Lattice.Separated u (Optics.result A φ d) F w a τ σ t s h := by
  intro q _ y hy z hz p v j hq hy' hz'
  obtain ⟨hq',he⟩ := tendsto_nhdsWithin_iff.mp hq
  have hl := logarithm ht hs hy' hq' hp
  have hb := probe ht hs hy' hq' hp hh hy
  obtain ⟨K,hK,hk⟩ := bounded ht hs hy' hq' hp he
  obtain ⟨B,hB⟩ := Lattice.scale_price hr.setup.free
  obtain ⟨M,hM⟩ := (kernel_compact hh).exists_bound_of_continuous (kernel_smooth h).continuous
  have hm (x : Point 2) : |kernel h x| ≤ max 1 M := by
    rw [← Real.norm_eq_abs]
    exact (hM x).trans (le_max_right ..)
  have ho : Tendsto (fun _ : ℕ => (0:Point 2)) u (𝓝 0) := tendsto_const_nhds
  refine limit hr A hρ ⟨Eventually.of_forall hρ,hv,hw,hv',hw',hz',hz,
    hl.tracks _ _ ho,hl.tracks _ _ hz'⟩ hd hA hf hl hb ?_
    (lt_of_lt_of_le one_pos (le_max_left 1 M)) (Eventually.of_forall fun _ _ => hm _)
    (Lattice.sourcePrice_pos hB.1 hK) ?_
    ((Lattice.length_smooth t hp.le y q).of_le (by simp))
    ((Lattice.direction_smooth t s y q hh hy.le).of_le (by simp)) (fun _ => hm _)
  · filter_upwards [hk,(Lattice.coordinate_limit hs hy').norm.eventually_const_le hy] with i hi hi'
    exact ⟨(Lattice.length_smooth _ hi.positive.le _ _).continuous,
      (Lattice.direction_smooth _ _ _ _ hh hi').continuous⟩
  filter_upwards [hk] with i hi p
  exact (hi.field_le (G := F i) (by rw [hr.setup.state]; exact hB) _ p).trans
    (mul_le_mul_of_nonneg_left (Lattice.chartDecay_le p) (Lattice.sourcePrice_pos hB.1 hK).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
