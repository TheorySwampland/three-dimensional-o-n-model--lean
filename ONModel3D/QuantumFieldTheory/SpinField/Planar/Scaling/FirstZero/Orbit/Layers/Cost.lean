module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cost.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mass

/-! Across a fixed wall every entry containing a thin window vanishes
by the mass bound. The two same-side entries retain the original unit
normalization, including after both reflection and charge exchange. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Return (Tail)
open Lower (wall image edge direct reverse Edges mass mass_bound_on mass_mirror mass_spot)
open Cloud (Stage mesh_limit spot)
open Replica.Free (Dose mirrorDose mirrorDose_mirrorDose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {U : Tail} {ι : Type*} {L : Filter ι} {a : ι → Stage} {v : ι → Dose}

private theorem Thin.mirror_zero (ht : Thin U L a v) (h : SeparatedBound ν z)
    {c : ℝ} (hc : 0 < c) {w : ι → Dose} {m : ℝ}
    (hw : ∀ t, w t ∈ [v t, spot 0 (a t)]) (hm : Tendsto (fun t => mass (w t)) L (𝓝 m)) :
    Tendsto (fun t => (Cloud.table ν z (a t).2 [v t]
      [mirrorDose 0 ((wall c).height (a t).2) (w t)]).re) L (𝓝 0) := by
  obtain ⟨δ,hδ,hgap⟩ := ht.mirror_gap hc
  obtain ⟨C,_,hC⟩ := mass_bound_on h hδ
  have hb := ((mesh_limit.mono_left (cluster_le U)).comp ht.stage).eventually hC
  simp only [Function.comp_apply] at hb
  have hz := (ht.small.const_mul C).mul hm
  rw [mul_zero, zero_mul] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hb, hgap, ht.pos] with t hbound hdist hv
  have hp : 0 ≤ w t := by
    rcases List.mem_cons.mp (hw t) with he | he
    · exact he.symm ▸ hv
    · rw [List.mem_singleton.mp he]
      exact (Cloud.cube_prob ..).1
  have hn := Descent.mirror_nonneg 0 ((wall c).height (a t).2) hp
  have he := hbound [v t] [mirrorDose 0 ((wall c).height (a t).2) (w t)]
    (by simpa [Cloud.Pos] using hv) (by simpa [Cloud.Pos] using hn)
    (by simpa only [List.forall_mem_singleton] using hdist _ List.mem_cons_self _ (hw t))
  simpa [Real.norm_eq_abs, mass_mirror] using he

theorem Thin.edges_at (ht : Thin U L a v) (h : SampleAt ν S z μ Γ U)
    {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun t => edge ν z (a t) (v t)) L (𝓝 1)) :
    Edges L (fun t => direct ν z c (a t) (v t)) (fun t => reverse ν z c (a t) (v t))
      (Γ.kernel 0 (image c)) := by
  have hv := ht.mirror_zero h.toSeparatedBound hc (w := v) (fun _ => List.mem_cons_self) ht.small
  have hx := ht.mirror_zero h.toSeparatedBound hc (w := fun t => spot 0 (a t)) (m := 1)
    (fun _ => by simp) (by simpa only [mass_spot] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1)))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ht.pos] with t hp
    exact Descent.surface h.free z (a t).2 0 ((wall c).height (a t).2)
      (x := spot 0 (a t)) (Cloud.cube_prob ..).1 hp
  · rintro (_ | _) (_ | _)
    · exact hv.congr fun t => Cloud.table_comm_re ν z (a t).2 [v t]
        [mirrorDose 0 ((wall c).height (a t).2) (v t)]
    · refine he.congr' (ht.pos.mono fun t hp => ?_)
      exact congrArg Complex.re (Descent.front_mirror h.free z (a t).2 0
        ((wall c).height (a t).2) (x := spot 0 (a t)) (Cloud.cube_prob ..).1 hp [true] [false])
    · exact he
    · exact (spot_image_limit_at h hc).comp ht.stage
  · rintro (_ | _) (_ | _)
    · refine hx.congr fun t => ?_
      have hr := Cloud.table_mirror_re h.free z (a t).2 0 ((wall c).height (a t).2) [v t]
        [mirrorDose 0 ((wall c).height (a t).2) (spot 0 (a t))]
      simp only [List.map_cons, List.map_nil, mirrorDose_mirrorDose] at hr
      exact hr.symm
    · exact he.congr fun t => (Cloud.table_comm_re ν z (a t).2 [spot 0 (a t)] [v t]).trans
        (Cloud.table_mirror_re h.free z (a t).2 0 ((wall c).height (a t).2)
          [v t] [spot 0 (a t)]).symm
    · exact he.congr fun t => Cloud.table_comm_re ν z (a t).2 [spot 0 (a t)] [v t]
    · exact hx

theorem Thin.edges (ht : Thin U L a v) (h : Sample ν S z μ Δ U)
    {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun t => edge ν z (a t) (v t)) L (𝓝 1)) :
    Edges L (fun t => direct ν z c (a t) (v t)) (fun t => reverse ν z c (a t) (v t))
      (powerKernel Δ 0 (image c)) :=
  ht.edges_at h.general hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
