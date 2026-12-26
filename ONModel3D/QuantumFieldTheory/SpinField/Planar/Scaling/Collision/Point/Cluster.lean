module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cluster.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Distance

/-! On a pair of packets with disjoint sets of opposite signs, every
sampling choice satisfies the same factorial bound. This gives a limit
along the fixed ultrafilter even with repetitions within either sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {L : Filter Stage}
    {P N : Stage → List Dose} {X Y : List (Point 2)}

theorem Packet.value_bound_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : SeparatedBound ν z) (hd : X.Disjoint Y) :
    ∃ C : ℝ, ∀ᶠ a in L, |value ν z P N a| ≤ C := by
  obtain ⟨ρ,hρ,hs⟩ := hp.gap hn hd
  obtain ⟨M,_,hsite⟩ := site_dist_bound_on h hρ
  refine ⟨(X.length.factorial : ℝ) * M^X.length,?_⟩
  filter_upwards [hp.length,hp.prob,hn.prob,hs,
    (mesh_limit.mono_left hl).eventually hsite] with a hk ha hb hd' he
  rw [value,table_sample]
  refine abs_sample_le_of_forall ha fun p hP => abs_sample_le_of_forall hb fun q hN => ?_
  rw [abs_of_nonneg (site_nonneg h.free z _ _ _),← hk,← hP.length_eq]
  refine he p q fun i hi j hj => ?_
  obtain ⟨w,hw,hi'⟩ := hP.mem hi
  obtain ⟨v,hv,hj'⟩ := hN.mem hj
  exact hd' w hw v hv i hi' j hj'

theorem Packet.value_bound (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) :
    ∃ C : ℝ, ∀ᶠ a in L, |value ν z P N a| ≤ C := by
  have _ := hg
  exact hp.value_bound_on hn hl h.separated hd

theorem Packet.tendsto_coeff (hp : Packet (cluster : Filter Stage) P X)
    (hn : Packet (cluster : Filter Stage) N Y) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) :
    Tendsto (value ν z P N) (cluster : Filter Stage) (𝓝 (coeff ν z P N)) := by
  apply tendsto_limUnder_of_bounded
  simpa only [Real.norm_eq_abs] using hp.value_bound hn cluster_le h hg hd

theorem Packet.tendsto_table (hp : Packet (cluster : Filter Stage) P X)
    (hn : Packet (cluster : Filter Stage) N Y) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => table ν z a.2 (P a) (N a)) (cluster : Filter Stage)
      (𝓝 (coeff ν z P N : ℂ)) := by
  refine (hp.tendsto_coeff hn h hg hd).ofReal.congr' ?_
  filter_upwards [hp.prob,hn.prob] with a ha hb
  exact (table_real h.free z a.2 ha.pos hb.pos).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
