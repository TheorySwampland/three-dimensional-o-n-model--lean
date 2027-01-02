module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Packet
import Mathlib.Tactic.Linarith

/-! Limits of reflected packet tables have a bounded holomorphic extension throughout the right half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})

variable (hm : Collision.HasProducts Q) (hp : PlanePositive Q)
    (hk : Conformal K Δ) (u v : Packet)

theorem support (u : Packet) :
    ∀ᶠ m in atTop, ∀ j, Half ((u.block m).f j) := by
  filter_upwards [eventually_all.mpr fun j =>
    Rotation.radius_tendsto.eventually_lt_const (u.pos j)] with m hm j
  have he := Current.Lattice.Identify.bump_support (Rotation.probes_bump u.x m j)
  refine ⟨(Rotation.probes_bump u.x m j).hasCompactSupport,?_⟩
  intro x hx
  have ht := (dist_le_pi_dist x (u.x j) 0).trans (Metric.mem_closedBall.mp (he hx))
  rw [Real.dist_eq] at ht
  linarith only [(abs_le.mp ht).1,hm j]

variable {ι : Type} [Fintype ι] (z : ι → Packet) (c : ι → ℝ)

def quadratic (K : Kernel 2) (z : ι → Packet) (c : ι → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, c i * c j * read K (z i) (z j) t

include hr hs hm hp hk

theorem table : Extends (quadratic K z c) := by
  let A (m : ℕ) : Table ι := ⟨fun i => (z i).block m,c⟩
  refine extend (f := fun m => gram Q (A m)) ?_ ?_ ?_
  · filter_upwards [eventually_all.mpr fun i => support (z i)] with m he
    exact spectral hm hr hk (A m) hp he
  · intro t ht
    exact tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (read_limit hr hs (z i) (z j) ht).const_mul (c i * c j)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (read_continuous hs (z i) (z j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
