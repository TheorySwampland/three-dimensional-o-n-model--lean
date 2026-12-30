module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Energy
import Mathlib.MeasureTheory.Measure.OpenPos

/-! For any angular record squeezed onto a compact set, the
magnetic germ bounds its prediction energy. There is no geometric
condition on the compact set or on its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Separation.Boundary (germ)
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {U : Ultrafilter ι} {l : Filter ι}
    {j : ι → ℕ} {h : Realizes ν S p u Q} {K : Set (Point 2)} {D : ι → Set Site}
    {F : Field 2 →ᵇ ℝ}

def Near (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (K : Set (Point 2)) (D : ι → Set Site) :=
  ∀ s > (0:ℝ), ∀ᶠ i in l, D i ⊆ table h (Metric.thickening s K) (j i)

theorem Near.envelope (hd : Near h U j K D) (hK : IsCompact K)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ι → Set Site, ∀ᶠ i in (U : Filter ι), D i ⊆ B i ∧
      replica (B i) (score h F (j i)) < energy Q F (germ K) + ε := by
  have hu : (U.map j : Filter ℕ) ≤ atTop := hj
  have hp : Tendsto j (U : Filter ι) (U.map j : Filter ℕ) := tendsto_map
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  have hb := (volume.dense_of_ae (stable hK hν ha hu)).exists_seq_strictAnti_tendsto 0
  obtain ⟨r,hr,he,ht⟩ := hb
  have hg := germ_limit (Q := Q) (K := K) hr.antitone (fun n => (he n).1) ht hf
  obtain ⟨n,hn⟩ := (hg.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  obtain ⟨hs,hb,hw⟩ := he n
  have hl := (hw.replica_limit hu hs hb hν hS hQ hf).comp hp
  exact ⟨fun i => table h (Metric.thickening (r n) K) (j i),
    (hd _ hs).and (hl.eventually_lt_const hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
