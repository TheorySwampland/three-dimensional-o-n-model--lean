module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cofinal

/-! Fix the ultimate ultrafilter before choosing the detectors.
Each bounded-distance test need be verified only along the induced
ultrafilter of widths and lattice spacings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance

open MeasureTheory Filter Critical Uniqueness
open Delete.Exterior (limits)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {J K : Type} {L : Filter J} {R : Filter K}
  {j : J → ℕ} {f : ℝ × K × J → Pair} {a : K → ℝ} {d A t : ℝ}
  {X : K → J → Wall.Observable} {V : ℝ → K → J → Wall.Observable}
  {U : Ultrafilter (ℝ × K × J)} {h : Realizes ν S p u Q}

theorem project (hU : (U : Filter _) ≤ limits L R) :
    (U.map Prod.snd : Filter (K × J)) ≤ R.curry L := by
  rw [Ultrafilter.coe_map]
  exact tendsto_snd.mono_left (hU.trans curry_le_prod)

theorem Uniform.slice (hu : Uniform L R (u ∘ j) f) (hS : IsRawField S) (ht : 0 < t)
    (hU : (U : Filter _) ≤ limits L R)
    (hc : ∃ᶠ y : ℝ in atTop, Clear h (U.map Prod.snd : Filter (K × J))
      (fun z => j z.2) (fun z => f (y,z)) t) :
    Clear h (U : Filter _) (fun z => j z.2.2) f t := by
  intro ε hε
  obtain ⟨y,hy,hc'⟩ := (hc.and_eventually
    (hu (2*t+1) (by positivity) _ (half_pos hε))).exists
  obtain ⟨F,hF⟩ := hy _ (half_pos hε)
  rw [Ultrafilter.coe_map,eventually_map] at hF
  have he : ∀ᶠ z in limits L R,
    ∀ G : Stress.Fixed.Observable,
      Ball ⌊(2*t+1) * (u ∘ j) z.2.2⌋₊ G →
        |(∫ σ, G σ ∂(fieldMeasure (f (y,z.2))).toMeasure) -
          ∫ σ, G σ ∂(fieldMeasure (f z)).toMeasure| ≤ ε/2 := hc'
  refine ⟨F,?_⟩
  filter_upwards [hF,he.filter_mono hU] with z hz hd
  have hm := (abs_le.mp (hd _ (F.support h hS (j z.2.2)))).1
  unfold Decision.scoreError at hz ⊢
  linarith! only [hz,hm]

theorem slice (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j L atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds (limits L R) (fun z => u (j z.2.2)) f d A)
    (hm : Tendsto (fun z => ∫ σ, (f z).source σ ∂vacuum) (limits L R) (𝓝 1))
    (hu : Uniform L R (u ∘ j) f)
    (hU : (U : Filter _) ≤ limits L R)
    (hc : ∀ t > (0:ℝ), ∃ᶠ y : ℝ in atTop,
      Clear h (U.map Prod.snd : Filter (K × J)) (fun z => j z.2) (fun z => f (y,z)) t) :
    Exclusion.Magnetic (U : Filter _) (fun z => j z.2.2) f h := by
  have hi : Tendsto (fun z : ℝ × K × J => j z.2.2) (limits L R) atTop :=
    Delete.Exterior.lift hj
  exact Restriction.magnetic h hν hS hp hi hw hb hm U hU fun t ht _ hM =>
    (clear_iff h hν hS (hi.mono_left hU) hM).mp (hu.slice hS ht hU (hc t ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance
