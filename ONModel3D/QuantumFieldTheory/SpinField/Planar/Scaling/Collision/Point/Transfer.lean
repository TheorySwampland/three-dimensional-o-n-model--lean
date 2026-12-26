module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Readout

/-! An estimate on arbitrarily split continuum labels controls every
fine-mesh realization, before any choice of a cluster point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {L : Filter Stage} {P N : Stage → List Dose} {X Y : List (Point 2)}
    {c ε η : ℝ}

theorem width_zero : Tendsto (Prod.fst : Stage → ℝ) fine (𝓝 0) :=
  width_limit.mono_right nhdsWithin_le_nhds

private theorem small_error (C : ℝ) (k l : ℕ) (hη : 0 < η) :
    ∀ᶠ a in fine, C * (((k+l:ℕ):ℝ)^2 * (125 * a.1^3)) ≤ η := by
  have ht := (((width_zero.pow 3).const_mul 125).const_mul (((k+l:ℕ):ℝ)^2)).const_mul C
  rw [zero_pow (by decide : 3 ≠ 0),mul_zero,mul_zero,mul_zero] at ht
  exact ht.eventually_le_const hη

theorem Estimate.transfer (he : Estimate ν z X Y c ε) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hP : Packet L P X) (hN : Packet L N Y)
    (hl : L ≤ fine) (hd : X.Disjoint Y) (hε : 0 ≤ ε) (hη : 0 < η) :
    ∀ᶠ a in L, |value ν z P N a - c| ≤ ε + η := by
  obtain ⟨r,hr,he⟩ := he
  obtain ⟨ρ,hρ,hgap⟩ := hP.gap hN hd
  have ht := hP.append hN hl hd
  obtain ⟨A,hA,hb⟩ := ht.bounded
  let k := X.length
  let l := Y.length
  let C := (k.factorial : ℝ) * (8 * Ring.factor Δ ρ)^k + |c|
  have hC : 0 ≤ C := by
    have := Ring.factor_pos Δ hρ
    unfold C
    positivity
  have hh : 0 < η/2 := by positivity
  have hu : ∀ᶠ a in fine, ∀ p q : List Site, p.length = k → q.length = l →
      (∀ i ∈ p ++ q, point a.2 i ∈ A) →
      (p ++ q).Pairwise (fun i j => a.1^2 ≤ dist (point a.2 i) (point a.2 j)) →
      |site ν z a.2 p q - Spot.list ν z (p.map (point a.2)) (q.map (point a.2))| ≤ η/2 := by
    rw [fine,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact uniform h k l hA (sq_pos_of_pos ht) hh
  filter_upwards [hP.length,hN.length,hP.prob,hN.prob,hP.located r hr,hN.located r hr,
    ht.small,hgap,hb,hu.filter_mono hl,(small_error C k l hh).filter_mono hl,
    width_pos.filter_mono hl,(mesh_limit.mono_left hl).eventually
      (site_dist_bound h.toRegular hg hρ)] with a hk hl' hp hn hx hy hs hg hb hu hcost hw hd
  rw [value,table_sample]
  refine (sample_pair_close_near hp hn (by positivity : 0 ≤ 125 * a.1^3) hs
    (add_nonneg hh.le hε) hC ?_ ?_).trans ?_
  · intro p q h1 h2
    have hu := hd p q (fun i hi j hj => by
      obtain ⟨w,hw,hi⟩ := h1.mem hi
      obtain ⟨v,hv,hj⟩ := h2.mem hj
      exact hg w hw v hv i hi j hj)
    rw [h1.length_eq,hk] at hu
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (site_nonneg h.free z _ _ _)]
    exact hu
  · intro p q h1 h2 hpair
    have hm (i) (hi : i ∈ p ++ q) : point a.2 i ∈ A :=
      hb.spots (h1.append h2) _ (List.mem_map_of_mem hi)
    refine (abs_sub_le _ _ _).trans (add_le_add
      (hu p q (h1.length_eq.trans hk) (h2.length_eq.trans hl') hm hpair)
      (he _ _ (nodup_point (sq_pos_of_pos hw) hpair) ?_ ?_))
    · exact List.forall₂_map_left_iff.mpr (hx p h1)
    exact List.forall₂_map_left_iff.mpr (hy q h2)
  · rw [List.length_append,hk,hl']
    exact (add_le_add le_rfl hcost).trans_eq (by ring)

theorem Readout.tendsto (he : Readout ν z X Y c) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hP : Packet L P X) (hN : Packet L N Y)
    (hl : L ≤ fine) (hd : X.Disjoint Y) :
    Tendsto (value ν z P N) L (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : 0 < ε/3 := by positivity
  filter_upwards [(he _ ht).transfer h hg hP hN hl hd ht.le ht] with a ha
  rw [Real.dist_eq]
  exact ha.trans_lt (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
