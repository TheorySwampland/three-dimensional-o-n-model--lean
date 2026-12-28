module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Scale

/-! Wall inputs for the low-charge exclusion. A single critical source
experiment provides both the charged trial and the disappearing wall.
All auxiliary choices are fixed before an unbounded family of real
doses is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory Critical Critical.Interaction
open NonGaussian (betaChi)
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {B K : ℕ} {n : ι → ℕ}
  {v : Belt Ω B K} {l : Filter ι} {T : ℕ → ℝ} {f : ι → Frame Ω} {b d : ℝ}

omit [MeasurableSpace Ω] in
/-- The one-axis response criterion in finite free cubes suffices for
all the moment estimates of a wall trial. The finite-order local bound
is the same one used by the homogeneous thermal table. -/
theorem Source.moment {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {s : Set ℝ}
    (h : Source l B K n f) (hB : 8 < B) (hK : 256 ≤ K) (hn : Tendsto n l atTop)
    (ht : Current.BoundedTwist) (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hl : ∀ᶠ M : ℕ in atTop, ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Thermal.Dose.Prediction.Local ν (Unit.T ν) M R 12 k (11/4) H)
    (ho : Prediction.Response l ν n) :
    Nonempty (Lattice l B K (Unit.T ν) n f) :=
  h.actual hB hK hn ht hg hν hS hp hs he hl (ho.one hν hn)

omit [MeasurableSpace Ω] in
/-- With the same two wall comparisons used at the cuts, the extra
thermal input can be tested on rare events at one lattice scale.
The source has to disappear only in the unheated vacuum. -/
theorem moment_of_events {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {s : Set ℝ}
    (hB : 8 < B) (hK : 256 ≤ K) (hn : Tendsto n l atTop)
    (ht : Current.BoundedTwist) (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hl : ∀ᶠ M : ℕ in atTop, ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Thermal.Dose.Prediction.Local ν (Unit.T ν) M R 12 k (11/4) H)
    (ho : Prediction.SmallEvents ν)
    (hc : ∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Delete.Cover (f i).pair B K (n i) d c)
    (hx : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0)) :
    Nonempty (Lattice l B K (Unit.T ν) n f) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨c,hc⟩ := exists_gt (max C 0)
  have h := source_of_cover ht hg ((le_max_right _ _).trans hc.le)
    (hC c ((le_max_left _ _).trans_lt hc)) hx
  exact h.moment hB hK hn ht hg hν hS hp hs he hl (ho.response hν hS hp hs he hl hn)

/-- The two endpoint weight and the single-wall response concern
exactly the same trials. The finer filter is independent of the dose. -/
theorem trial [l.NeBot] (hn : Tendsto n l atTop) (hT : Tendsto (T ∘ n) l atTop)
    (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hp : ∀ᶠ i in l, ∀ u ∈ Set.Icc (betaChi / 2) betaChi,
      (v.law (n i) u).toMeasure.map v.spin =
        (Ring.Lattice.state K (Ring.radius B K (n i)) u).toMeasure)
    (hex : ∀ᶠ i in l, ∃ κ, (f i).Experiment v (n i) b κ)
    (hpair : Tendsto (fun i => ∫ σ, (f i).pair.source σ ∂vacuum) l (𝓝 1))
    (hd : ∀ e, Nonempty (Detection l v n f b e))
    (h : Lattice l B K T n f) :
    Charged l v n d (fun i => (f i).trial v (n i) b d) ∧
      ∃ᶠ q : ℝ in atTop, ∃ e,
        Tendsto (reading v (fun i => (f i).trial v (n i) b d) T n q e)
          (Ultrafilter.of l : Filter ι) (𝓝 0) :=
  ⟨charged hn hex hpair hd,
    (h.toSeries (hg.mono fun _ hi => hi.fits)).frequently hT hg hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
