module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Lattice

/-! Wall inputs for the low-charge exclusion. A single critical source
experiment provides both the charged trial and the disappearing wall.
All auxiliary choices are fixed before an unbounded family of real
doses is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {B K : ℕ} {n : ι → ℕ}
  {v : Belt Ω B K} {l : Filter ι} {T : ℕ → ℝ} {f : ι → Frame Ω} {b d : ℝ}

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
