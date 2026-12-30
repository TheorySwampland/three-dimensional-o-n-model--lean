module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Measured
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Collinearity of the two physical forecasts kills a packet whose thermal
meter vanishes. A cluster value of its mirror is enough. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Wall.Separation.Patch.Density (part part_nonneg part_cost)
open Selection.Threshold (Fiber)
open Mixing (borel borel_pow transition transition_bound)
open Positive.Cross (Frame Space wave)
open Thermal.Exclusion.Delete.Exterior (Motion System radius_limit time_order plate_limit)
open Stress.Fixed.Construction.Displacement (coord_le)

open Mixing (factor factor_pos distance)
open Mirror (Packet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Fiber} [CompleteSpace P.E]
    {u : Ultrafilter ℕ} {C : Frame P (u : Filter ℕ)} {G : Motion P}
    {n r : ℕ → ℕ} {X : ℕ → Observable} {J : ℕ} {B d e : ℝ}

open Critical Critical.Interaction NonGaussian
open Equator.Rigid (Measured)
open Uniqueness (Realizes)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Mirror (pairing bond)
open Uniqueness.Rank.Radial.Wall.Read.Word

omit [CompleteSpace P.E] in
theorem pairing_limit (hν : IsFreeBoundaryState betaChi ν) (hu : (u : Filter ℕ) ≤ atTop)
    {Y : ℕ → Observable} (hx : Packet ν d n r X) (hy : Packet ν d n r Y) {x y : P.E}
    (h₁ : Strong C (fun i => borel (10*n i) (exchange (X i))) x)
    (h₂ : Strong C (fun i => borel (10*n i) (exchange (Y i))) y) :
    Tendsto (fun i => pairing ν (n i) (X i) (Y i)) u (𝓝 ⟪x,y⟫_ℝ) := by
  refine (h₁.pair h₂).congr' ?_
  filter_upwards [(hx.small 1).filter_mono hu] with i hi
  have hsub := Finset.coe_subset.mpr (Critical.Cut.box_subset (show r i ≤ 10*n i by omega))
  exact (pairing_borel hν (hx.test i).scalar.bounded (hy.test i).scalar.bounded
    ((hx.support i).mono hsub) ((hy.support i).mono hsub)).symm

omit [CompleteSpace P.E] in
theorem vanish (hν : IsFreeBoundaryState betaChi ν) (hu : (u : Filter ℕ) ≤ atTop)
    (hs : Thermal.Unit.Scale ν n e) (hz : ∀ i, Scalar.meter ν (n i) (X i) = 0)
    (hx : Packet ν d n r X) (hy : Packet ν d n r (fun i => bond ν (n i)))
    {x y : P.E} (h₁ : Strong C (fun i => borel (10*n i) (exchange (X i))) x)
    (h₂ : Strong C (fun i => borel (10*n i) (exchange (bond ν (n i)))) y)
    (hline : y ≠ 0 → ∃ c : ℝ, x = c • y) :
    MapClusterPt 0 atTop (fun i => pairing ν (n i) (X i) (X i)) := by
  have hyy : ⟪y,y⟫_ℝ ≠ 0 := by
    rw [tendsto_nhds_unique (pairing_limit hν hu hy hy h₂ h₂) ((Mirror.pairing_limit hν hs).mono_left hu)]
    positivity
  have hxy : ⟪x,y⟫_ℝ = 0 := tendsto_nhds_unique (pairing_limit hν hu hx hy h₁ h₂)
    (tendsto_const_nhds.congr fun i => (Mirror.pairing_null hν (hz i)).symm)
  obtain ⟨c,hc⟩ := hline (fun h => hyy (by rw [h,inner_zero_left]))
  rw [hc,real_inner_smul_left] at hxy
  have hx' := pairing_limit hν hu hx hx h₁ h₁
  rw [hc,(mul_eq_zero.mp hxy).resolve_right hyy,zero_smul,inner_zero_left] at hx'
  exact hx'.mapClusterPt.mono hu

variable {S : LatticeFamily} {p : RealTest}

theorem eliminates_of_packets (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (hzero : ∀ (m : ℕ → ℕ) (Q : FieldLaw 2), Realizes ν S p m Q →
      Bond.Detected Q (dimension p Q) (candidate p Q) → Thermal.Unit.Scale ν m (candidate p Q) →
      ∀ b X, (∀ α > (0:ℝ), Packet ν (candidate p Q+α) m b X) →
        (∀ α > (0:ℝ), Packet ν (candidate p Q+α) m b (fun i => bond ν (m i))) →
        (∀ i, Scalar.meter ν (m i) (X i) = 0) →
        MapClusterPt 0 atTop (fun i => pairing ν (m i) (X i) (X i))) :
    Budget.Eliminates ν := by
  have hb := Variable.Start.recovers hν hS hp hw
  by_contra h
  have ht := Current.bounded_twist
  obtain ⟨k,C,U,L,hb'⟩ := Scalar.bound hν hS hp (hb.onClusters hν hp) (fun _ he => he.2) ht
  obtain ⟨δ,hδ,hbad⟩ := Budget.failure hν hb' h
  choose r n X h using hbad
  have hp' (i) : i+1 ≤ n i := (Nat.le_mul_of_pos_right _ (by
    have := (h i).start
    omega)).trans (h i).large
  obtain ⟨u,hu,hn⟩ := strictMono_subseq_of_id_le (u := n)
    (fun i => (Nat.le_succ _).trans (hp' i))
  have hn' (i) : 0 < (n ∘ u) i := (Nat.succ_pos _).trans_le (hp' _)
  obtain ⟨v,Q,hv,hQ,_⟩ := probe_extract hν hS hp (vanishing_reciprocal hn hn')
  let z : Realizes ν S p ((n ∘ u) ∘ v) Q := ⟨hn.comp hv,fun i => hn' (v i),hQ⟩
  have hd := hb.exponents hν hp z.cluster
  rw [← Thermal.Dose.Recovery.energy_eq hν hS hp hw z.cluster hd] at hd
  have hs := hb.scale hν hp z.strict z.limit hd
  have hx := Budget.packets h (hu.comp hv) (hn.comp hv) hs
  have hc := hzero _ Q z hd hs _ _ hx (fun α ha => (hx α ha).reference hν ha hb' hs)
    (fun i => (h (u (v i))).null)
  obtain ⟨k,hk,hlim⟩ := hc.tendsto_subseq
  have ht' := ((hx 1 one_pos).reindex hk).vanishes hν ht hlim
  exact hδ.not_ge (ge_of_tendsto' ht' fun i => (h (u (v (k i)))).lower)

theorem flow_of_packets (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (hzero : ∀ (m : ℕ → ℕ) (Q : FieldLaw 2), Realizes ν S p m Q →
      Bond.Detected Q (dimension p Q) (candidate p Q) → Thermal.Unit.Scale ν m (candidate p Q) →
      ∀ b X, (∀ α > (0:ℝ), Packet ν (candidate p Q+α) m b X) →
        (∀ α > (0:ℝ), Packet ν (candidate p Q+α) m b (fun i => bond ν (m i))) →
        (∀ i, Scalar.meter ν (m i) (X i) = 0) →
        MapClusterPt 0 atTop (fun i => pairing ν (m i) (X i) (X i))) :
    ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  have hb := Variable.Start.recovers hν hS hp hw
  exact Thermal.Dose.Recovery.of_eliminates (eliminates_of_packets hν hS hp hw hzero) hν hp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
