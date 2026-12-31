module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Diagonal
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Primary
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A single diverging range of lattice dilations for the two ends of
a primary approximation. The dilation schedules can be different, as
when the inner schedule consists of selected running maxima. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction NonGaussian Planar.Scaling
open Equator.Rigid.Special (primaryLaws)
open Equator.Orbit (timeAct tendsto_timeAct timeAct_mem)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {Q P P' : FieldLaw 2} {t u v : ℕ → ℝ}
  (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

local notation "Y" => law ν S (probeUnit ν S p) ∘ spacing

include hν hS hp

theorem extract_primary (hQ : Q ∈ clusterLaws ν S p)
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot) :
    ∃ P ∈ primaryLaws ν S p, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun j => timeAct p (u (k j)) Q) atTop (𝓝 P) := by
  let K := clusterLaws ν S p
  have : TopologicalSpace.MetrizableSpace K := Equator.clusterLaws_metrizable hν hS hp
  have : CompactSpace K := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let x (j : ℕ) : K := ⟨timeAct p (u j) Q,timeAct_mem hν hS hp hQ _⟩
  obtain ⟨P,k,hk,h⟩ := CompactSpace.tendsto_subseq x
  have hl : Tendsto (fun j => timeAct p (u (k j)) Q) atTop (𝓝 P.val) :=
    tendsto_subtype_rng.mp h
  exact ⟨P.val,primary_of_orbit hν hS hp hQ
    (hu.imp (fun hu => hu.comp hk.tendsto_atTop) (fun hu => hu.comp hk.tendsto_atTop))
    hl,k,hk,hl⟩

private theorem lattice_track (ht : Tendsto t atTop atTop)
    (hQ : Tendsto (Y ∘ t) atTop (𝓝 Q)) (u : ℕ → ℝ) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ Track Y (fun i k => t i + u k)
      (fun k => timeAct p (u k) Q) J := by
  refine track (Equator.probe_trajectory hν hS hp)
    (ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2)))
    ?_ (fun j => tendsto_atTop_add_const_right atTop (u j) ht)
    (fun j => tendsto_timeAct hν hS hp ht hQ (tendsto_const_nhds (x := u j)))
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

theorem two_tracks (ht : Tendsto t atTop atTop)
    (hQ : Tendsto (Y ∘ t) atTop (𝓝 Q)) (u v : ℕ → ℝ) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧
      Track Y (fun i k => t i + u k) (fun k => timeAct p (u k) Q) J ∧
      Track Y (fun i k => t i + v k) (fun k => timeAct p (v k) Q) J := by
  obtain ⟨J,hJ,h₁⟩ := lattice_track hν hS hp ht hQ u
  obtain ⟨K,hK,h₂⟩ := lattice_track hν hS hp ht hQ v
  exact ⟨fun i => min (J i) (K i),tendsto_atTop.mpr (fun l =>
    ((hJ.eventually_ge_atTop l).and (hK.eventually_ge_atTop l)).mono fun _ h => le_min h.1 h.2),
    h₁.shorten fun _ => min_le_left ..,h₂.shorten fun _ => min_le_right ..⟩

set_option maxHeartbeats 400000 in
/-- The lattice sequence is kept intact. Every moving level up to the
common horizon approaches the set of primary laws if the level diverges. -/
theorem horizon (ht : Tendsto t atTop atTop) (hQ : Tendsto (Y ∘ t) atTop (𝓝 Q))
    (hu : Tendsto u atTop atBot) (hv : Tendsto v atTop atTop) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧
      Approaches (fun i k => Y (t i + u k)) J (primaryLaws ν S p) ∧
      Approaches (fun i k => Y (t i + v k)) J (primaryLaws ν S p) := by
  have ha := ((Equator.probe_trajectory hν hS hp).mem Q).mpr ⟨t,ht,hQ⟩
  obtain ⟨J,hJ,h₁,h₂⟩ := two_tracks hν hS hp ht hQ u v
  exact ⟨J,hJ,h₁.approaches fun k hk => extract_primary (u := u ∘ k) hν hS hp ha (.inr (hu.comp hk)),
    h₂.approaches fun k hk => extract_primary (u := v ∘ k) hν hS hp ha (.inl (hv.comp hk))⟩

/-- Both prescribed endpoint laws are realized on the same subsequence
of the original row. The additional predicates may differ at every level. -/
theorem common_mesh {W : ℕ → ℕ → Prop} (ht : Tendsto t atTop atTop)
    (hQ : Tendsto (Y ∘ t) atTop (𝓝 Q)) (hu : Tendsto u atTop atBot)
    (hv : Tendsto v atTop atTop)
    (hl : Tendsto (fun j => timeAct p (u j) Q) atTop (𝓝 P))
    (hr : Tendsto (fun j => timeAct p (v j) Q) atTop (𝓝 P'))
    (hw : ∀ j, ∀ᶠ i in atTop, W j i) :
    P ∈ primaryLaws ν S p ∧ P' ∈ primaryLaws ν S p ∧
      ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ j, W j (i j)) ∧
        Tendsto (fun j => t (i j) + u j) atTop atTop ∧
        Tendsto (fun j => t (i j) + v j) atTop atTop ∧
        Tendsto (fun j => Y (t (i j) + u j)) atTop (𝓝 P) ∧
        Tendsto (fun j => Y (t (i j) + v j)) atTop (𝓝 P') := by
  have ha := ((Equator.probe_trajectory hν hS hp).mem Q).mpr ⟨t,ht,hQ⟩
  obtain ⟨_,hJ,h₁,h₂⟩ := two_tracks hν hS hp ht hQ u v
  exact ⟨primary_of_orbit hν hS hp ha (.inr hu) hl,primary_of_orbit hν hS hp ha (.inl hv) hr,
    h₁.select_both h₂ hJ hl hr hw⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
