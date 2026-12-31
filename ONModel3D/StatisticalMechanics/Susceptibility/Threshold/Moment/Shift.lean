module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Move a small prediction into an arbitrary containing cube. The same
comparison constant works for every positive integral moment, even when
the two radii differ by less than a factor of two. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar Planar.Scaling Planar.Scaling.Thermal
open Thermal.Heated.Rigid.Truncate (high high_nonneg high_pow)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row prediction gibbsAverage freeCube)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead
open MeasureTheory Critical
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction.Displacement (add_mem)
open Stress.Fixed.Construction.WallGate
open Detect.Displacement.Posterior (Costs)
open StatisticalMechanics (move mem_move volumeLaw)

variable {s R t n p : ℕ} {x : Site} {β C A : ℝ} {X : Observable}

private theorem inside (hx : x ∈ box t) (h : s+t ≤ R) :
    move x (box s) ⊆ box R := by
  intro y hy
  have hm : y - x ∈ box s := (mem_move x _).mp (by simpa using hy)
  simpa only [sub_add_cancel] using Cut.box_subset h (add_mem hm hx)

set_option maxHeartbeats 600000 in
private theorem translated (hβ : 0 ≤ β) (hc : Costs β n C A) (hn : n ≤ s)
    (hs : s ≤ R) (hx : x ∈ box (R-s)) (hX : IsBoundedObservable X)
    (hd : DependsOn X (box s : Set Site)) :
    (∫ σ, |moveRead x X σ| ∂(freeCube β R).toMeasure) ≤
      C * ∫ σ, |X σ| ∂(freeCube β s).toMeasure := by
  have hs' := hc.lower.trans hn
  have H : Family (box (4*R)) (fun _ : Unit => move x (box (4*s)))
      (fun _ => move x (box s)) (fun _ => move x (cubeWall (4*s))) :=
    ⟨fun _ => inside hx (by omega), fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (cube_disjoint (by omega)),
      fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩
  have hu := H.bounded_estimate hβ ⟨0, origin_mem _⟩
    (C := fun _ => C) (F := fun _ => moveRead x X) (fun _ => hc.pos)
    (fun _ => (hc.inner s hn).move_by x) (fun _ => hX.translate x)
    (fun _ => Stress.Fixed.shift_dependsOn hd x)
  have he : (∫ σ, |moveRead x X σ| ∂(volumeLaw β (move x (box (4*s))) 0 (exterior 0)).toMeasure) =
      ∫ σ, |X σ| ∂(freeCube β s).toMeasure := Detect.shifted_integral (F := fun ω => |X ω|)
        hX.1.abs x _
  simp only [Fintype.prod_unique, he] at hu
  exact hu

theorem shifted :
    ∃ s₀ : ℕ, ∃ C > (0 : ℝ), ∀ {β ν}, Row β ν → ∀ (s R p : ℕ) (X : Observable) (x : Site),
      s₀ ≤ s → 1 ≤ s → s ≤ R → x ∈ box (R-s) → 0 < p → Continuous X →
      DependsOn X (box s : Set Site) → high β p (moveRead x X) R ≤ C * high β p X s := by
  obtain ⟨n,C,A,h⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  refine ⟨n,max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro β ν hν s R p X x hn hs hsR hx hp hX hd
  let Y := gibbsAverage β (box (s-1)) X
  have hy : Continuous Y := Heated.Rigid.continuous_update _ hX
  have hy' : DependsOn Y (box s : Set Site) :=
    (Detect.wall_dependsOn hs hX.measurable hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have he : moveRead x Y = gibbsAverage β (move x (box (s-1))) (moveRead x X) :=
    Detect.gibbsAverage_shift hX.measurable x _
  have hh : high β p (moveRead x Y) R = high β p (moveRead x X) R := by
    unfold high
    rw [he, Detect.gibbsAverage_tower (X := moveRead x X) (inside (s := s-1) (R := R-1) hx (by omega))
      ((IsBoundedObservable.of_continuous hX).translate x)]
  have ht := translated hν.pos.le (h β ⟨hν.pos,hν.le⟩) hn hsR hx (X := fun σ => |Y σ|^p)
    (.of_continuous (hy.abs.pow p)) (fun _ _ h' => congrArg (fun z : ℝ => |z|^p) (hy' h'))
  simp only [moveRead,Function.comp_apply,abs_pow,abs_abs] at ht
  have hc : C ≤ (max 1 C)^p :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left ..) hp.ne')
  rw [← hh]
  refine le_of_pow_le_pow_left₀ hp.ne'
    (mul_nonneg (zero_le_one.trans (le_max_left ..)) (high_nonneg ..)) ?_
  rw [mul_pow, high_pow β hp X s]
  exact (Heated.Rigid.Truncate.high_wall hp (by omega)
    (Heated.Rigid.Truncate.Moment.shift_continuous x hy)).trans
      (ht.trans (mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => by positivity)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
