module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Magnetic.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Germ
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A countable list of failed alphabet sizes can be preserved
in the selection of a regular sequence. This gives a fixed
alphabet along the original ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery (Cut location)
open Recovery.Block (Contains Generates)
open Recovery.Block.Distance (sample Gap One)
open Recovery.Cell (read Row)
open Metric (thickening)
open Collar (Stable)
open Screen (Accurate)
open scoped Classical Topology

namespace Magnetic

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {h : Realizes ν S p u Q}
    {K E V : Set (Point 2)} {hK : IsCompact K} {s d : ℝ} {v : ℚ} {b : ℕ → Recovery.Cut}
    {a : ℕ → Spacing}

theorem transfer (hs : Stable hK ν a U s) (hu : (U : Filter ℕ) ≤ atTop)
    {P : ℕ → ℕ → Prop} (ht : ∀ n, Tendsto n atTop atTop →
      Stable hK ν (a ∘ n) atTop s → ∀ᶠ m in atTop, ∀ᶠ k in atTop, P m (n k)) :
    ∀ᶠ m in atTop, ∀ᶠ i in (U : Filter ℕ), P m i := by
  let I := {m // ¬ ∀ᶠ i in (U : Filter ℕ), P m i}
  let D (m : I) := 𝓟 {i | ¬P m.val i}
  let L : Filter ℕ := atTop ⊓ ⨅ m : I, D m
  have hL : (U : Filter ℕ) ≤ L :=
    le_inf hu (le_iInf fun m => le_principal_iff.mpr
      (Ultrafilter.eventually_not.mpr m.property))
  obtain ⟨n,hn,hg⟩ := hs.select hL
  filter_upwards [ht n (hn.mono_right inf_le_left) hg] with m hm
  by_contra he
  have hh : Tendsto n atTop (D ⟨m,he⟩) :=
    hn.mono_right (inf_le_right.trans (iInf_le D ⟨m,he⟩))
  obtain ⟨_,hbad,hgood⟩ := ((tendsto_principal.mp hh).and hm).exists
  exact hbad hgood

theorem accurate (hs : Stable hK ν (Window.mesh h) U s) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hv : s < v)
    (hb : Generates (thickening s K) Q b) (he : E ⊆ (thickening v K)ᶜ) (hd : 0 < d) :
    ∀ᶠ m in atTop, ∀ᶠ n in (U : Filter ℕ),
      Accurate (Collar.table h (thickening s K) n) (Collar.table h E n)
        (fun σ => read b m (Window.normalized h n σ)) d := by
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  refine transfer hs hu fun n hn ht => ?_
  exact sequence ht hν hS (ha.comp hn) (h.limit.1.comp hn) hQ hv hb he hd

theorem regional (h : Realizes ν S p u Q) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hK : IsCompact K) (hV : IsOpen V) (hk : K ⊆ V) (hd : 0 < d) :
    ∃ (D : Set (Point 2)) (b : ℕ → Recovery.Cut), IsOpen D ∧ K ⊆ D ∧ D ⊆ V ∧
      Generates D Q b ∧ ∀ E : Set (Point 2), E ⊆ Vᶜ →
      ∃ m : ℕ, ∀ᶠ n in (U : Filter ℕ), Accurate (Collar.table h D n) (Collar.table h E n)
        (fun σ => read b m (Window.normalized h n σ)) d := by
  obtain ⟨ε,hε,he⟩ := hK.exists_thickening_subset_open hV hk
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  obtain ⟨s,⟨_,hs⟩,hs₀,hs'⟩ := (volume.dense_of_ae (Collar.stable hK hν ha hu)).exists_between hε
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hs'
  obtain ⟨b,hb⟩ := Recovery.Block.generates (thickening s K) Q
  refine ⟨_,b,Metric.isOpen_thickening,Metric.self_subset_thickening hs₀ _,
    (Metric.thickening_mono hs'.le _).trans he,hb,fun E hE => ?_⟩
  exact (accurate hs hu hν hS hQ hv hb
    (hE.trans (Set.compl_subset_compl.mpr ((Metric.thickening_mono hv'.le _).trans he))) hd).exists

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
