module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Subrecord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Dyadic

/-! Assemble a single cut without specifying any lattice label of the
hole. The retained label is allowed to use the extended plane. The
charge laws on that plane are tested only by finite magnetic scores
of the hole and individual levels of the retained label. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
open QFTInfra.Foundation Recovery.Smooth
open Recovery (location)

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {A : ι → Finset Site} {c : Cut l A}
  {P : ι → Γ → Pair} {χ : Γ}

/-- An extended planar experiment. The two comparisons with a mixture
are unlabelled. No charge classifier or branch comparison on the
lattice is part of these data. -/
structure Plane (h : Realizes ν S p u Q) (j : ι → ℕ) (t : ℝ)
    (c : Cut l A) (P : ι → Γ → Pair) (χ : Γ) where
  U : Set (Point 2)
  inside : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t
  support : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ c.D i
  b : (Exterior.Window U → ℝ) → Γ
  measurable : Measurable b
  surface : Surface h l j t (b ∘ Exterior.record U) c.B
  calibration : Calibrated h l j t c.H c.R
  G : ι → Set Site
  E : ι → Set Site
  extra : ∀ i, G i ⊆ E i
  wall : ∀ i, c.W i ⊆ E i
  meet : ∀ i, G i ∩ c.W i = c.H i
  a : ι → Spin → Γ
  observed : ∀ i, Measurable (a i)
  retained : ∀ i, DependsOn (a i) (G i)
  V : ι → Γ → ProbabilityMeasure Spin
  w : ProbabilityMeasure Γ
  origin : 0 < w.toMeasure.real {0}
  target : 0 < w.toMeasure.real {χ}
  fixed : ∀ k, ∃ M, Registers h l j (windows inside) (fun i => V i k) a k M b
  forward : Dominates l E (fun i => mix w (V i)) (fun i => replaced (G i) (c.J i))
  reverse : Dominates l E (fun i => replaced (G i) (c.J i)) (fun i => mix w (V i))
  ordinary : Dominates l E (fun i => (V i 0).toMeasure) (fun _ => vacuum)
  patch : ∀ k, Dominates l c.D (fun _ => vacuum) (fun i => (V i k).toMeasure)
  insert : ∀ k, Dominates l c.W (fun i => (fieldMeasure (P i k)).toMeasure)
    (fun i => (V i k).toMeasure)
  remove : Dominates l c.W (fun i => (V i χ).toMeasure)
    (fun i => (fieldMeasure (P i χ)).toMeasure)
  left : Dominates l c.D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)
  right : Dominates l c.R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)

theorem Plane.labels (d : Plane h j t c P χ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    ∃ L : ι → Spin → Γ, c.Local h j t L ∧ c.Measures P χ L := by
  let g := windows d.inside
  let b := d.b ∘ takeRecord g
  have hb : Measurable b := d.measurable.comp (takeRecord_measurable _)
  have hs : Surface h l j t (b ∘ Annulus.read t) c.B := d.surface
  have hd : Nearby h l j t c.D (b ∘ Annulus.read t) :=
    windows_nearby d.inside d.support d.measurable
  obtain ⟨L,hl,ht⟩ := Cut.localize hs hd d.calibration hb hν hS hj
  have hw := windows_supported hS d.inside d.support
  have hu := Table.subrecord g d.measurable ht
  refine ⟨L,hl,Cut.Measures.of_offset hj d.wall d.extra d.meet hl.measurable hl.support
    d.observed d.retained (fun k => ?_) d.forward d.reverse d.origin d.target
    d.insert d.ordinary d.remove d.left d.right⟩
  obtain ⟨M,hm⟩ := d.fixed k
  exact hm.sector d.observed hu (fun i => (hl.support i).mono (c.left i)) hw (d.patch k)
    hν hS hj

theorem Plane.opened {U : Ultrafilter ι} {c : Cut (U : Filter ι) A}
    (d : Plane h j t c P χ) (hc : Contest (U : Filter ι) P χ A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (U : Filter ι) atTop) :
    Opened h U j (fun i => P i χ) t χ := by
  obtain ⟨L,hl,hb⟩ := d.labels hν hS hj
  exact ⟨A,c,L,P,fun _ => rfl,hc,hl,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
