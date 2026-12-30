module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Build

/-! Keep a finite face and allow a separate choice of core
radius. The remote table may be thick and on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

open Forward.Region (chamber record localSet outside local_out table band_far)

structure Aperture (h : Realizes ν S p u Q) (t w s : ℝ) (R : ℕ → Set Site) : Prop where
  width : 0 < w
  room : 16*w < t
  outer : 5*w/2 < Turn.outsideRadius w s
  finite : ∀ᶠ n in atTop, (face h t w s n).Finite
  off : ∀ᶠ n in atTop, Disjoint (R n) (face h t w s n)
  far : ∀ᶠ n in atTop, ∀ x ∈ R n, 5*w/2 ≤ dist (location (Window.mesh h n) x) (center t)

def remote (h : Realizes ν S p u Q) (t w s : ℝ) (R : ℕ → Set Site) (n : ℕ) :=
  bandAt h t w s n ∪ R n

def whole (h : Realizes ν S p u Q) (t w s : ℝ) (R : ℕ → Set Site) (n : ℕ) :=
  face h t w s n ∪ R n

namespace Aperture

variable (f : Aperture h t w s R)
include f

theorem pos : 0 < t := by linarith only [f.width,f.room]

theorem small : Turn.insideRadius w s < w := by
  have he : Turn.insideRadius w s + Turn.outsideRadius w s = 3*w := by
    unfold Turn.insideRadius Turn.outsideRadius
    ring
  linarith only [f.outer,f.width,he]

theorem finite_band : ∀ᶠ n in atTop, ∃ K : Finset Site, (K : Set Site) = bandAt h t w s n := by
  filter_upwards [f.finite] with n hn
  have hk : (bandAt h t w s n).Finite := hn.subset Set.sdiff_subset
  exact ⟨hk.toFinset,hk.coe_toFinset⟩

theorem layout : ∀ᶠ n in atTop,
    Layout (chamber t u w n) (face h t w s n) (remote h t w s R n)
      (bandAt h t w s n) (localSet h t w s n) := by
  have hw := f.width
  filter_upwards [table h f.pos hw f.room f.small f.outer,f.off,f.far,
    outside h f.pos (by positivity : 0 < 3*w/4) (by linarith : 3*w/4 < w)]
    with n hl ho hf hi
  refine ⟨?_,?_,hl.band,hl.patch⟩
  · refine Set.Subset.antisymm ?_ (fun _ hx => ⟨hx.1,.inl hx⟩)
    rintro x ⟨hx,hx'|hx'⟩
    · exact hx'
    exact (Set.disjoint_left.mp ho hx' hx).elim
  intro x hx hx'
  have hh : w ≤ dist (location (Window.mesh h n) x) (center t) :=
    hx.elim (fun he => band_far he)
      (fun he => (show w ≤ 5*w/2 by linarith).trans (hf x he))
  exact hh.not_gt (Metric.mem_ball.mp (hi hx'))

theorem outside_panels (ha : 0 < a) :
    ∀ᶠ n in atTop, localSet h t w s n ∪ R n ⊆
      Collar.table h (Forward.Region.zone t w a true ∪ Forward.Region.zone t w a false)ᶜ n := by
  filter_upwards [local_out h f.width f.room f.outer ha,f.far] with n hl hf x hx
  rcases hx with hx|hx
  · exact hl (.inl hx)
  exact fun he => he.elim (fun ht => ht.2.1.not_ge (hf x hx))
    (fun ht => ht.2.1.not_ge (hf x hx))

end Aperture
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
