module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Wing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Report.Compare

/-! Use the outer band for the first comparison and the
complete regular ring for the second. Both experiments read
the same face with the same underlying coupling. -/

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

open Turn (insideRadius outsideRadius closedWall openWall ring hole wing boxAt localBox)

namespace Design

variable {V : Set (Point 2)} (f : Design Q t w s)
include f

theorem broad (h : Realizes ν S p u Q) :
    Aperture h t w s (wing h t w s) := by
  refine ⟨f.width,f.room,f.lower,f.finite h,.of_forall fun _ =>
    Set.disjoint_left.mpr (fun _ hx => hx.2),?_⟩
  filter_upwards [Forward.Region.far h f.width f.room f.lower] with n hn x hx
  refine hn _ ⟨⟨.inl hx.1,fun he => hx.2 ?_⟩,fun he => hx.2 he.1⟩
  have hw : w < outsideRadius w s := by linarith only [f.lower,f.width]
  exact Turn.mem_face.mpr ⟨he.1,he.2.1.trans hw,he.2.2.trans hw⟩

theorem first_ring (h : Realizes ν S p u Q) :
    Ring h t w s (insideRadius w s/2) (bandAt h t w s) := by
  have hd : insideRadius w s/2 ≤ w/2 := by linarith only [f.width,f.tiny]
  refine ⟨hd,.of_forall fun _ => Set.Subset.rfl,.of_forall fun _ => Set.sdiff_subset,?_⟩
  exact .of_forall fun _ _ hx he => (Metric.mem_ball.mp he).not_ge
    ((show insideRadius w s/2 ≤ w by linarith only [hd,f.width]).trans
      (Forward.Region.band_far hx))

theorem second_ring (h : Realizes ν S p u Q) :
    Ring h t (fine w) (scale w s) (insideRadius w s/2) (ring h t w s) := by
  refine ⟨?_,.of_forall (f.band_inside h),?_,.of_forall (f.gap h)⟩
  · unfold fine
    linarith only [f.width,f.tiny]
  rw [f.face_eq h]
  exact .of_forall (Turn.ring_subset h t w s)

theorem inside_table (h : Realizes ν S p u Q) (hv : V ⊆ openWall t w) :
    ∀ᶠ n in atTop, Collar.table h V n ⊆ hold (ring h t w s) (extra h t w s V) n := by
  filter_upwards [(level_limit h f.pos).eventually_const_le
    (show t/4 < t by linarith only [f.pos])] with n hn x hx
  by_cases hf : x ∈ face h t w s n
  · left
    by_contra hr
    have hz : x ∈ hole h t w s n := ⟨hf,hr⟩
    obtain ⟨ha,hb⟩ := Turn.hole_small hz
    rcases (hv hx).2.2 with hc|hc|hc
    · have hy : location (Window.mesh h n) x 2 = (Window.mesh h n).val * (level t u n:ℝ) := by
        simp [location,(Turn.mem_face.mp hf).1]
      exact hc.not_ge (hn.trans_eq hy.symm)
    · linarith only [hc,ha,f.width,f.tiny]
    linarith only [hc,hb,f.width,f.tiny]
  exact .inr ⟨hx,hf⟩

theorem compatible (h : Realizes ν S p u Q) (hV : closedWall t w ⊆ V)
    (hv : V ⊆ openWall t w) :
    ∀ᶠ n in atTop,
      let T := Collar.table h V n
      let H := hold (ring h t w s) (extra h t w s V) n
      let O := whole h t w s (extra h t w s V) n
      remote h t w s (wing h t w s) n ⊆ T ∧ T ⊆ H ∧
      face h t w s n ∩ H ⊆ ring h t w s n ∧ face h t w s n ⊆ O ∧ T ⊆ O := by
  filter_upwards [Turn.wing_remote h f.width f.room f.lower f.upper,f.inside_table h hv] with n hn hj
  refine ⟨hn.trans (Set.preimage_mono hV),hj,?_,Set.subset_union_left,?_⟩
  · rintro x ⟨hx,hx'|hx'⟩
    · exact hx'
    exact (hx'.2 hx).elim
  exact fun x hx => (Classical.em (x ∈ face h t w s n)).elim Or.inl (fun he => .inr ⟨hx,he⟩)

end Design
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
