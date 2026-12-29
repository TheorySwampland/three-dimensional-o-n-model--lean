module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Cutting an induced graph along a concentric cube leaves a positive
interaction on the two shells adjacent to the cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Cut

open NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate Stress.Fixed.Gap
open Critical.Cut (box_subset crossing_ends crossing_disjoint mem_crossing)
open StatisticalMechanics.PhaseDiagram.Pressure (box_succ)

variable {Ω D : Finset Site} {R : ℕ}

private theorem crossing_wall (hR : 0 < R) {e : LatticeBond}
    (he : e ∈ Critical.Cut.crossing (box R)) :
    e.1 ∈ cubeWall R ∪ cubeWall (R+1) ∧ target e ∈ cubeWall R ∪ cubeWall (R+1) := by
  have hn : e ∉ Critical.Cut.crossing (box (R-1)) := fun hx =>
    Finset.disjoint_left.mp (crossing_disjoint (by omega : R-1 < R)) hx he
  have hb : box (R-1) ⊆ box R := box_subset (Nat.sub_le R 1)
  have haway : e.1 ∉ box (R-1) ∧ target e ∉ box (R-1) := by
    rcases mem_crossing.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨fun h => hn (mem_crossing.mpr (.inl ⟨h, fun h' => hy (hb h')⟩)),
        fun h => hy (hb h)⟩
    · exact ⟨fun h => hx (hb h),
        fun h => hn (mem_crossing.mpr (.inr ⟨fun h' => hx (hb h'),h⟩))⟩
  have hw {x : Site} (hx : x ∈ box (R+1)) (ha : x ∉ box (R-1)) :
      x ∈ cubeWall R ∪ cubeWall (R+1) := by
    by_cases hi : x ∈ box R
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hi⟩)
  exact ⟨hw (crossing_ends he).1 haway.1, hw (crossing_ends he).2 haway.2⟩

private theorem induced_ferro (o : ↥Ω) (D : Finset Site) :
    Pressure.Ferro (induced betaChi o D) :=
  Pressure.Ferro.graph _ _ (XY.freeCoupling_nonneg betaChi_pos.le D Ω)

theorem split (o : ↥Ω) (hD : D ⊆ Ω) (hR : 0 < R) :
    ∃ Z : Pressure.Reading ↥Ω, Pressure.Ferro Z ∧
      Pressure.Supported (region Ω (cubeWall R ∪ cubeWall (R+1))) Z ∧
      induced betaChi o D =
        induced betaChi o (D ∩ box R) * induced betaChi o (D \ box R) * Z := by
  let J (e : ↥(incidentBonds Ω)) :=
    if e.val.1 ∈ D ∧ target e.val ∈ D ∧ e.val ∈ Critical.Cut.crossing (box R)
      then betaChi else 0
  have hJ : XY.freeCoupling betaChi D Ω =
      XY.freeCoupling betaChi (D ∩ box R) Ω + XY.freeCoupling betaChi (D \ box R) Ω + J := by
    funext e
    by_cases hx : e.val.1 ∈ D <;> by_cases hy : target e.val ∈ D <;>
      by_cases hx' : e.val.1 ∈ box R <;> by_cases hy' : target e.val ∈ box R <;>
      simp [J, XY.freeCoupling, mem_crossing, hx, hy, hx', hy']
  refine ⟨Twist.graphWeight (first o) (last o) J, Pressure.Ferro.graph _ _
    (fun _ => ite_nonneg betaChi_pos.le le_rfl), ?_, ?_⟩
  · intro z w h
    refine Twist.graphWeight_congr _ _ _ fun e he => ?_
    have hm : e.val.1 ∈ D ∧ target e.val ∈ D ∧ e.val ∈ Critical.Cut.crossing (box R) :=
      of_not_not fun hn => he (ite_eq_right hn)
    obtain ⟨hx,hy⟩ := crossing_wall hR hm.2.2
    exact ⟨h _ (by simpa [first, WallGate.index, hD hm.1] using hx),
      h _ (by simpa [last, WallGate.index, hD hm.2.1] using hy)⟩
  · funext z
    simp only [induced, hJ, Twist.graphWeight_add, Pi.mul_apply]

theorem inside (o : ↥Ω) (hD : D ⊆ Ω) (hR : 0 < R) :
    ∃ Z : Pressure.Reading ↥Ω, Pressure.Ferro Z ∧
      Pressure.Supported (region Ω (box (R+1))) Z ∧
      induced betaChi o D = induced betaChi o (D \ box R) * Z := by
  obtain ⟨Z,hZ,hs,he⟩ := split o hD hR
  have hl : D ∩ box R ⊆ box (R+1) := Finset.inter_subset_right.trans (box_succ R)
  have hw : cubeWall R ∪ cubeWall (R+1) ⊆ box (R+1) :=
    Finset.union_subset (Finset.sdiff_subset.trans (box_succ R)) Finset.sdiff_subset
  refine ⟨induced betaChi o (D ∩ box R) * Z, (induced_ferro o _).mul hZ, ?_, ?_⟩
  · intro z w h
    exact congrArg₂ (· * ·)
      (induced_depends betaChi o (Finset.inter_subset_left.trans hD) z w
        (fun i hi => h i (region_mono hl hi)))
      (hs z w (fun i hi => h i (region_mono hw hi)))
  · simpa only [mul_comm (induced betaChi o (D ∩ box R)) (induced betaChi o (D \ box R)),
      mul_assoc] using he

theorem outside (o : ↥Ω) (hD : D ⊆ Ω) (hR : 0 < R) :
    ∃ Z : Pressure.Reading ↥Ω, Pressure.Ferro Z ∧
      Pressure.Supported (region Ω (Ω \ box (R-1))) Z ∧
      induced betaChi o D = induced betaChi o (D ∩ box R) * Z := by
  obtain ⟨Z,hZ,hs,he⟩ := split o hD hR
  have hb : box (R-1) ⊆ box R := box_subset (Nat.sub_le R 1)
  refine ⟨induced betaChi o (D \ box R) * Z, (induced_ferro o _).mul hZ, ?_, ?_⟩
  · intro z w h
    refine congrArg₂ (· * ·) (induced_depends betaChi o (Finset.sdiff_subset.trans hD) z w
      fun i hi => h i (mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property, ?_⟩)))
      (hs z w fun i hi => h i (mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property, ?_⟩)))
    · intro ha
      exact (Finset.mem_sdiff.mp (mem_region.mp hi)).2 (hb ha)
    · rcases Finset.mem_union.mp (mem_region.mp hi) with hi | hi
      · exact (Finset.mem_sdiff.mp hi).2
      · intro ha
        exact (Finset.mem_sdiff.mp hi).2 (by simpa only [Nat.add_sub_cancel] using hb ha)
  · simpa only [mul_assoc] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Cut
end
