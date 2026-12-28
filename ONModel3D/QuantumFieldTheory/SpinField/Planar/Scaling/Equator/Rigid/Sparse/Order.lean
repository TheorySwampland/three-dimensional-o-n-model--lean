module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Select

/-! In the asymmetric comparison the weight belongs to the first
mesh. After proving inversion at its cluster, the weight cancels
from the order relation between two different cluster readings.
Interchanging the clusters therefore gives equality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Reflect (positive index channel normalized sites_along vanishing)
open UniqueCFT.Kelvin (positions)
open FirstZero.Ball (Away)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2} {η : ℝ}
    {m : ℕ} {x : Config 2 (m+m)} (h : Comparison ν)
    (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include h hg hν hS hp

theorem Comparison.le (hc : Compare ν x) (hP : P ∈ clusterLaws ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hi : Function.Injective x) (hz : Away x) :
    channel (normalizedKernel P) (signs m m) x ≤ channel (normalizedKernel Q) (signs m m) x := by
  have hk := normalized_conformal (h.primary hg hν hS hp hP).2
  have he : channel (normalizedKernel P) (signs m m) (positions x) =
      FirstZero.Ball.weight (index P) x * channel (normalizedKernel P) (signs m m) x := by
    rw [channel, channel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have ht : normalizedKernel P (m+m) l (positions x) =
        FirstZero.Ball.weight (index P) x * normalizedKernel P (m+m) l x :=
      (hk _ l x hi).2 hz
    rw [ht, mul_left_comm]
  have hw : 0 < FirstZero.Ball.weight (index P) x :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hz i)) _
  apply le_of_mul_le_mul_left _ hw
  rw [← he]
  exact hc.limit hg hν hS hp hP hQ hi hz

theorem Comparison.charge (hc : Compare ν x) (hQ : Q ∈ clusterLaws ν S p)
    (hi : Function.Injective x) (hz : Away x) :
    Tendsto (fun j => positive ν x j / (axial ν (j+1) / 2) ^ m) atTop
      (𝓝 (channel (normalizedKernel Q) (signs m m) x)) := by
  simp only [← normalized hν]
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hP : P ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  have he := le_antisymm (h.le hg hν hS hp hc hP hQ hi hz) (h.le hg hν hS hp hc hQ hP hi hz)
  rw [← he]
  exact ⟨k, (sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1).charge _ hi⟩

theorem Comparison.tests : Tests ν := by
  have ha := vanishing (u := id) tendsto_id
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp ha
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, ha.subseq hk, hl.1⟩
  refine h.mono fun m hm => ?_
  have hc := restrict hm (U := fun y => CauchySeq (fun j =>
    positive ν y j / (axial ν (j+1) / 2) ^ m))
    (fun _ hi hz ht => (h.charge hg hν hS hp ht hQ hi hz).cauchySeq)
  obtain ⟨z, hz, _, _, hs⟩ := hc
  exact ⟨z, hz, hs⟩

theorem Comparison.singleton (hQ : Q ∈ clusterLaws ν S p) : clusterLaws ν S p = {Q} :=
  ((h.tests hg hν hS hp).subsingleton hg hν hS hp).eq_singleton_of_mem hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
