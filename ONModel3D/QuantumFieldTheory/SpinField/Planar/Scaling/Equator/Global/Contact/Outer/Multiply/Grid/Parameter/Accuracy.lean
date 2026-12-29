module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Accuracy.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Collar

/-! One regular enlargement makes the original exterior digit prediction
accurate after adding the grid strips for any admissible grid cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

include r hν hS ha hl hn ht he hi hw hreg in
/-- The same regular enlargement serves every admissible side length
and the full finite family of bounded magnetic signals. -/
theorem Collar.grid_accuracy {k : ℕ → ℕ}
    (hk : Transports ρ ν.toMeasure μ π G (fun n => table (block (k n) (g.exteriorSites t w n)))
      (J μ (g.D w \ g.B w)))
    {ι : Type*} [Fintype ι] {b : ι → ℕ → Config → ℝ} {X : ι → Field 2 → ℝ}
    (hb : ∀ j i, MemLp (b j i) 2 ν.toMeasure) (hX : ∀ j, MemLp (X j) 2 μ.toMeasure)
    (hs : ∀ j, Square ρ (fun i => b j i ∘ π i) (X j ∘ G))
    (hface : ∀ j i, Measurable[Recovery.Plane.face] (b j i))
    (hunit : ∀ j i σ, |b j i σ| ≤ 1)
    {v ε : ℝ} (hv : w < v) (hε : 0 < ε) :
    ∃ u ∈ Ioo w v, u ∈ Ioo (0:ℝ) 1 ∧ u ∉ g.aligned gridAxes ∧
      (∀ i : Domain, u ∉ exceptional μ (g.region i)) ∧
      ∀ m : ℕ, let s := (g.bufferCover u m).cells
        tiles (side m) 0 s ⊆ g.B w →
        ∀ᶠ n : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ j,
          (∫ σ, (ν.toMeasure[b j i | table (block (k i)
            (sites t alignedPose (g.D w \ tiles (side m) (width n w) s) i))] σ -
            ν.toMeasure[b j i | table (block (k i) (g.exteriorSites t w i))] σ)^2 ∂ν.toMeasure) ≤ ε := by
  have hhalf : 0 < ε/2 := half_pos hε
  obtain ⟨u,hu,hu₀,haxes,hu_reg,houter⟩ :=
    g.exterior_forecast r hν hS ha hl hn ht he hi hw hreg hk hb hX hs hv hhalf
  refine ⟨u,hu,hu₀,haxes,hu_reg,?_⟩
  intro m s hfit
  have hslit := Slit.magnetic_gap_family r hν hS ha hl hn
    (g.buffer_avoids_axes hu₀ haxes m) hhalf hface hunit hX hs
  have hwidth : Tendsto (fun n => width n w) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨width_tendsto w,.of_forall fun n => width_pos n w⟩
  filter_upwards [hwidth.eventually hslit] with n hn'
  let A := tiles (side m) (width n w) s
  have hA : Sweep.Window A := tiles_window _ _ _
  have hAB : A ⊆ g.B w := (tiles_subset_zero m (width_pos n w).le s).trans hfit
  have hin : g.B u ⊆ g.B w := g.B_anti hu.1.le
  have hout : g.D w ⊆ g.D u := g.D_mono hu.1.le
  filter_upwards [hn',houter] with i hslit_i houter_i
  let F := sites t alignedPose A i
  let B₀ := sites t alignedPose (g.B w) i
  let B₁ := sites t alignedPose (g.B u) i
  let D₀ := sites t alignedPose (g.D w) i
  let D₁ := sites t alignedPose (g.D u) i
  have hJ : (↑(raised (D₁ \ B₁)) : Set Site) ⊆
      Recovery.Plane.Footprint.Exterior.Grid.sites (a i) (g.B u)ᶜ := by
    change (↑(raised (sites t alignedPose (g.D u) i \ sites t alignedPose (g.B u) i)) :
      Set Site) ⊆ _
    rw [← congrFun (aligned_diff (g.D_window u) (g.B_window u) t) i,
      raised_aligned he ((g.D_window u).sdiff (g.B_window u)) i]
    exact image_mono (preimage_mono fun _ hx => hx.2)
  have hP : (↑(raised (B₁ \ F)) : Set Site) ⊆
      Recovery.Plane.Footprint.Exterior.Grid.sites (a i)
        (g.B u ∩ Slit.band (Grid.centers (side m) s) (width n w)) := by
    change (↑(raised (sites t alignedPose (g.B u) i \ sites t alignedPose A i)) :
      Set Site) ⊆ _
    rw [← congrFun (aligned_diff (g.B_window u) hA t) i,
      raised_aligned he ((g.B_window u).sdiff hA) i]
    exact image_mono (preimage_mono (g.buffer_missing_band m))
  have hE (p : ℝ) : g.exteriorSites t p i =
      sites t alignedPose (g.D p) i \ sites t alignedPose (g.B p) i :=
    congrFun (aligned_diff (g.D_window p) (g.B_window p) t) i
  intro j
  have hdiff := houter_i j
  rw [hE,hE] at hdiff
  have hgap := hslit_i (raised (D₁ \ B₁)) (raised (B₁ \ F)) hJ hP j
  have hgain := gain_between (k := k i) (hb j i)
    (Outer.sites_mono (g.B_window w) hAB t alignedPose i)
    (Outer.sites_mono (g.B_window w) hin t alignedPose i)
    (Outer.sites_mono (g.D_window u) hout t alignedPose i) hdiff hgap
  change (∫ σ, (ν.toMeasure[b j i | table (block (k i)
    (sites t alignedPose (g.D w \ A) i))] σ -
      ν.toMeasure[b j i | table (block (k i) (g.exteriorSites t w i))] σ)^2 ∂ν.toMeasure) ≤ ε
  rw [congrFun (aligned_diff (g.D_window w) hA t) i,hE]
  simpa only [add_halves] using hgain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
