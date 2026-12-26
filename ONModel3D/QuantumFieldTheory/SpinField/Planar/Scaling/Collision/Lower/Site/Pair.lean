module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The double positive label at the origin can be isolated by a time
plane. The two negative labels may be arbitrary packets with distinct
limiting points at positive times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot joint table Packet)
open Replica.Free (Dose)
open scoped Topology

theorem tendsto_origin (Δ : ℝ) {ι : Type*} {L : Filter ι} {f : ι → Point 2} {x : Point 2}
    (hf : Tendsto f L (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a => powerKernel Δ 0 (f a)) L (𝓝 (powerKernel Δ 0 x)) := by
  have hc : ContinuousAt (powerKernel Δ 0) x :=
    (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt.rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr hx.symm)).ne')
  exact hc.tendsto.comp hf

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem pair_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    {N : Stage → List Dose} {x y : Point 2}
    (hn : Packet (cluster : Filter Stage) N [x,y])
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a => (table ν z a.2 [spot 0 a, spot 0 a] (N a)).re)
      (cluster : Filter Stage) (𝓝 (joint ν z [0,0] [x,y])) := by
  obtain ⟨w,hw⟩ := Cloud.isolated_left (x := 0) (U := []) (V := [x,y]) (by simp [hx,hy])
  have he := Cloud.resolved_one h hg hu hc hw (by simp [hne]) 2
  exact Cloud.Readout.tendsto he h hg ((Cloud.packet_points [0,0]).mono cluster_le)
    hn cluster_le (hw.replicate_disjoint (by simp) 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
