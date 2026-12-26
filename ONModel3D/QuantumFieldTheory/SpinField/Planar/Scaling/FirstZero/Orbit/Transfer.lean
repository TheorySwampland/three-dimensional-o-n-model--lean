module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Transfer

/-! A fixed positive splitting width gives a uniform estimate along the
selected tail. The geometric error from close pairs then tends to zero
as the width shrinks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open Return (Tail)
open Harmonic.Spatial (point)
open Cloud (Stage Packet site)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {L : Filter Stage} {P N : Stage → List Dose} {X Y : List (Point 2)}
    {c ε η : ℝ}

theorem Estimate.transfer_on (he : Estimate U ν z X Y c ε) (h : Snapshot ν S z μ U)
    (hP : Packet L P X) (hN : Packet L N Y) (hl : L ≤ fine U) (hd : X.Disjoint Y)
    (hε : 0 ≤ ε) (hη : 0 < η) :
    ∀ᶠ a in L, |Cloud.value ν z P N a - c| ≤ ε + η := by
  obtain ⟨r,hr,he⟩ := he
  obtain ⟨ρ,hρ,hgap⟩ := hP.gap hN hd
  have hf := hl.trans (fine_le U)
  have ht := hP.append hN hf hd
  obtain ⟨A,hA,hb⟩ := ht.bounded
  let k := X.length
  let l := Y.length
  obtain ⟨M,hM,hsite⟩ := Cloud.site_dist_bound_on h.toSeparatedBound hρ
  let C := (k.factorial : ℝ) * M^k + |c|
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hh : 0 < η/2 := by positivity
  have hu : ∀ᶠ a in fine U, ∀ p q : List Site, p.length = k → q.length = l →
      (∀ i ∈ p ++ q, point a.2 i ∈ A) →
      (p ++ q).Pairwise (fun i j => a.1^2 ≤ dist (point a.2 i) (point a.2 j)) →
      |site ν z a.2 p q - list U ν z (p.map (point a.2)) (q.map (point a.2))| ≤ η/2 := by
    rw [fine,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with t hpos
    exact uniform_on h k l hA (sq_pos_of_pos hpos) hh
  filter_upwards [hP.length,hN.length,hP.prob,hN.prob,hP.located r hr,hN.located r hr,
    ht.small,hgap,hb,hu.filter_mono hl,(Cloud.small_error C k l hh).filter_mono hf,
    Cloud.width_pos.filter_mono hf,
    (Cloud.mesh_limit.mono_left hf).eventually hsite]
    with a hk hl' hp hn hx hy hs hg hb hu hcost hw hd
  rw [Cloud.value,Cloud.table_sample]
  refine (Cloud.sample_pair_close_near hp hn (by positivity : 0 ≤ 125 * a.1^3) hs
    (add_nonneg hh.le hε) hC ?_ ?_).trans ?_
  · intro p q h1 h2
    have hu := hd p q (fun i hi j hj => by
      obtain ⟨w,hw,hi⟩ := h1.mem hi
      obtain ⟨v,hv,hj⟩ := h2.mem hj
      exact hg w hw v hv i hi j hj)
    rw [h1.length_eq,hk] at hu
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (Cloud.site_nonneg h.free z _ _ _)]
    exact hu
  · intro p q h1 h2 hpair
    have hm (i) (hi : i ∈ p ++ q) : point a.2 i ∈ A :=
      hb.spots (h1.append h2) _ (List.mem_map_of_mem hi)
    refine (abs_sub_le _ _ _).trans (add_le_add
      (hu p q (h1.length_eq.trans hk) (h2.length_eq.trans hl') hm hpair)
      (he _ _ (Cloud.nodup_point (sq_pos_of_pos hw) hpair) ?_ ?_))
    · exact List.forall₂_map_left_iff.mpr (hx p h1)
    exact List.forall₂_map_left_iff.mpr (hy q h2)
  · rw [List.length_append,hk,hl']
    exact (add_le_add le_rfl hcost).trans_eq (by ring)

theorem Readout.tendsto_on (he : Readout U ν z X Y c) (h : Snapshot ν S z μ U)
    (hP : Packet L P X) (hN : Packet L N Y) (hl : L ≤ fine U) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z P N) L (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : 0 < ε/3 := by positivity
  filter_upwards [(he _ ht).transfer_on h hP hN hl hd ht.le ht] with a ha
  rw [Real.dist_eq]
  exact ha.trans_lt (by linarith)

theorem Estimate.transfer (he : Estimate U ν z X Y c ε) (h : Sample ν S z μ Δ U)
    (hP : Packet L P X) (hN : Packet L N Y) (hl : L ≤ fine U) (hd : X.Disjoint Y)
    (hε : 0 ≤ ε) (hη : 0 < η) :
    ∀ᶠ a in L, |Cloud.value ν z P N a - c| ≤ ε + η :=
  Estimate.transfer_on he h.snapshot hP hN hl hd hε hη

theorem Readout.tendsto (he : Readout U ν z X Y c) (h : Sample ν S z μ Δ U)
    (hP : Packet L P X) (hN : Packet L N Y) (hl : L ≤ fine U) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z P N) L (𝓝 c) :=
  Readout.tendsto_on he h.snapshot hP hN hl hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
