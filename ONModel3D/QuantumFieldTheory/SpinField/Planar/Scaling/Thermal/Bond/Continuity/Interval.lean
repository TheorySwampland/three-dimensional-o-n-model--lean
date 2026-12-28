module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Connected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import Mathlib.Topology.Order.IntermediateValue

/-! The set of logarithmic doubling limits of the original heat unit
is an attained closed interval. Its endpoints need not be identified
in order to obtain a uniform margin from the magnetic powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Equator (clusterLaws_connected clusterLaws_compact)
open Equator.Law (dimension continuousOn_dimension)
open scoped Topology

def slope (ν : State) (n : ℕ) := -Real.log (Unit.doubling ν n) / Real.log 2

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
include h hν hf

theorem Recovers.energy_range (hQ : Q ∈ clusterLaws ν S f) :
    1/2 < dimension f Q ∧ dimension f Q ≤ 3/4 ∧ 2*dimension f Q ≤ energy Q ∧
      energy Q + 1/1000 < min (4*dimension f Q) (11/4) := by
  have hd := h.exponents hν hf hQ
  obtain ⟨_,ha,hl⟩ := hQ
  exact hd.interval hν hS (Selection.probe_limit_of_tendsto hν hS hf ha hl)

theorem Recovers.slope_set :
    {e | MapClusterPt e atTop (slope ν)} = energy '' clusterLaws ν S f := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu,ht⟩ := MapClusterPt.tendsto_subseq he
    have hs : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
    have hp (i : ℕ) : 0 < u (i+1) := Nat.zero_lt_of_lt (hu (Nat.succ_pos i))
    have ha := vanishing_reciprocal (hu.comp hs) hp
    obtain ⟨k,Q,hk,hc,_⟩ := probe_extract hν hS hf ha
    have hl := h.energy_limit hν hf (ha.subseq hk) hc.1
    refine ⟨Q,⟨_,ha.subseq hk,hc.1⟩,tendsto_nhds_unique ?_ (ht.comp (hs.comp hk).tendsto_atTop)⟩
    exact hl.congr fun i => congrArg (slope ν) (meshRadius_reciprocal _ (hp (k i)))
  rintro ⟨Q,⟨a,ha,hl⟩,rfl⟩
  exact MapClusterPt.of_comp (meshRadius_tendsto ha) (h.energy_limit hν hf ha hl).mapClusterPt

theorem Recovers.slope_interval :
    ∃ A ∈ clusterLaws ν S f, ∃ B ∈ clusterLaws ν S f,
      1 < energy A ∧ energy A ≤ energy B ∧ energy B + 1/1000 < 11/4 ∧
      {e | MapClusterPt e atTop (slope ν)} = Set.Icc (energy A) (energy B) := by
  have hK := clusterLaws_compact hν hS hf
  have hL := clusterLaws_connected hν hS hf
  have ht := h.continuousOn_energy hν hf
  obtain ⟨A,hA,hmin⟩ := hK.exists_isMinOn hL.nonempty ht
  obtain ⟨B,hB,hmax⟩ := hK.exists_isMaxOn hL.nonempty ht
  obtain ⟨hl,_,hh,_⟩ := h.energy_range hν hf hA
  have hu := (lt_min_iff.mp (h.energy_range hν hf hB).2.2.2).2
  refine ⟨A,hA,B,hB,by linarith only [hl,hh],hmin hB,hu,?_⟩
  rw [h.slope_set hν hf]
  refine Set.Subset.antisymm ?_ (hL.isPreconnected.intermediate_value hA hB ht)
  rintro _ ⟨Q,hQ,rfl⟩
  exact ⟨hmin hQ,hmax hQ⟩

/-- The constants are chosen on the magnetic cluster set, before
choosing an integer sequence or a limiting exponent. -/
theorem Recovers.uniform_gap (ht : Current.BoundedTwist) :
    ∃ η > (0 : ℝ), ∀ Q ∈ clusterLaws ν S f,
      1 + η ≤ 2 * dimension f Q ∧ 2 * dimension f Q + η ≤ energy Q ∧
      energy Q + 1/1000 + η ≤ min (4 * dimension f Q) (11/4) := by
  let gap (Q : FieldLaw 2) := min (2 * dimension f Q - 1)
    (min (energy Q - 2 * dimension f Q) (min (4 * dimension f Q) (11/4) - (energy Q + 1/1000)))
  have hd := continuousOn_dimension hν hS hf
  have he := h.continuousOn_energy hν hf
  have hc : ContinuousOn gap (clusterLaws ν S f) :=
    ((continuousOn_const.mul hd).sub continuousOn_const).inf
      ((he.sub (continuousOn_const.mul hd)).inf
        (((continuousOn_const.mul hd).inf continuousOn_const).sub (he.add continuousOn_const)))
  obtain ⟨P,hP,hmin⟩ := (clusterLaws_compact hν hS hf).exists_isMinOn
    (clusterLaws_connected hν hS hf).nonempty hc
  obtain ⟨hl,_,_,hu⟩ := h.energy_range hν hf hP
  have hh := (h.exponents hν hf hP).strict (cluster_wick hν hS hf hP) (h.double hν hf ht hP)
  have hp : 0 < gap P := lt_min (by linarith only [hl]) (lt_min (sub_pos.mpr hh) (sub_pos.mpr hu))
  refine ⟨gap P,hp,fun Q hQ => ?_⟩
  obtain ⟨hx,hy,hz⟩ := (show gap P ≤ 2 * dimension f Q - 1 ∧
      gap P ≤ energy Q - 2 * dimension f Q ∧
      gap P ≤ min (4 * dimension f Q) (11/4) - (energy Q + 1/1000) from by
    simpa only [gap,le_min_iff] using (show gap P ≤ gap Q from hmin hQ))
  exact ⟨by linarith only [hx],by linarith only [hy],by linarith only [hz]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
