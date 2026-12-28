module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Lattice

/-! Uniform approximation by finite sums of magnetic moments. A row
is chosen before the physical law or its realizing mesh. No uniform
rate for convergence of the mesh readings is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Collision (State)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {X : Type*} {Q : X → ↥(clusterLaws ν S p)} {g : X → ℝ}

def Measured (Q : X → ↥(clusterLaws ν S p)) (g : X → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ d : Row, ∀ x : X, ∀ a : ℕ → Spacing, Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 (Q x).val) →
    ∀ᶠ j in atTop, dist (d.grid ν (probeUnit ν S p) (a j)) (g x) ≤ ε

theorem Measured.of_sync (d : Row) (h : ∀ x : X, ∀ a : ℕ → Spacing, Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 (Q x).val) →
    Tendsto (fun j => d.grid ν (probeUnit ν S p) (a j)) atTop (𝓝 (g x))) :
    Measured Q g := by
  refine fun ε hε => ⟨d,fun x a ha ht => ?_⟩
  exact (Metric.tendsto_nhds.mp (h x a ha ht) ε hε).mono fun _ he => he.le

theorem Measured.approximate (h : Measured Q g)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Row, ∀ x : X, dist (d.eval (Q x).val) (g x) ≤ ε := by
  obtain ⟨d,hd⟩ := h ε hε
  refine ⟨d,fun x => ?_⟩
  obtain ⟨a,ha,ht⟩ := (Q x).property
  exact le_of_tendsto ((d.sync hν hS hp (Q x) a ha ht).dist tendsto_const_nhds)
    (hd x a ha ht)

theorem Measured.continuous [TopologicalSpace X] (h : Measured Q g)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 4 := by positivity
  obtain ⟨d,hd⟩ := h.approximate hν hS hp he
  have hc : Continuous (fun y => d.eval (Q y).val) := (d.continuous hν hS hp).comp hQ
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto x) _ he] with y hy
  have hxy := dist_triangle (g y) (d.eval (Q y).val) (g x)
  have hxx := dist_triangle (d.eval (Q y).val) (d.eval (Q x).val) (g x)
  rw [dist_comm (g y) (d.eval (Q y).val)] at hxy
  linarith [hd x,hd y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
