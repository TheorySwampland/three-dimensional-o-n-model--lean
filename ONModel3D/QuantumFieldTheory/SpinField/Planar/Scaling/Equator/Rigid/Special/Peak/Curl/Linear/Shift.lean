module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Transplant a small-wall prediction. Resample inside the shifted wall
before cutting the smaller free cube out of the larger one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open QFTInfra.LatticeMaximalCorrelation (shift)
open Filter
open StatisticalMechanics (move mem_move)
open Displacement (add_mem)
open Displacement.Posterior (Costs Local neighborhood_shift)
open Displacement.Report (wall)

variable {n r b : ℕ} {x : Site} {X : Observable} {D A : ℝ}

private theorem distant (hx : x ∈ box (3*n)) (hr : 16*n ≤ r) (hn : 0 < n)
    {Y : Observable} (hy : WallTest r Y) :
    DependsOn Y (↑(move x (box (n-1))) : Set Site)ᶜ := by
  intro σ τ he
  refine hy.support fun y h => he y (fun hm => ?_)
  have h' : y - x ∈ box (n-1) := (mem_move x _).mp (by simpa using hm)
  refine (Finset.mem_sdiff.mp h).2 ?_
  simpa only [sub_add_cancel] using
    Cut.box_subset (show n-1+3*n ≤ r-1 by omega) (add_mem h' hx)

private theorem transplant (h : Costs b D A) (hn : b ≤ n) (hr : 16*n ≤ r)
    (hx : x ∈ box (3*n)) (hX : Local n X) :
    prediction (shift x X) r ≤ D * prediction X n := by
  have hn' : 0 < n := (by norm_num : 0 < 2).trans_le (h.lower.trans hn)
  have hr' : 0 < r := by omega
  have hx' := Cut.box_subset (show 3*n ≤ r by omega) hx
  have hb : IsBoundedObservable (shift x X) := hX.bounded.translate x
  have hs : DependsOn (shift x X) (box r : Set Site) := by
    intro σ τ e
    exact hX.depends fun z hz => e (x+z)
      (Cut.box_subset (show 3*n+n ≤ r by omega) (add_mem hx hz))
  obtain ⟨Y,hy,he⟩ := exists_wallTest hr' hb.1 (hb.integrable _) hs
  have hy' : IsBoundedObservable Y := ⟨hy.measurable,1,hy.unit⟩
  have hu := Gap.Report.integral_free_update (neighborhood_shift hn' (by omega) hx')
    hb hy' (distant hx hr hn' hy)
  have he' : shift x (wall n X) = gibbsAverage (move x (box (n-1))) (shift x X) :=
    gibbsAverage_shift hX.bounded.1 x _
  have hl := hX.wall hn'
  have ht : IsBoundedObservable (shift x (wall n X)) := hl.bounded.translate x
  rw [← he'] at hu
  have ht' : prediction (shift x X) r =
      ∫ σ, shift x (wall n X) σ * Y σ ∂(freeCube r).toMeasure := he.trans hu
  rw [ht',prediction_wall hX.bounded.1]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((integral_mono ((ht.mul hy').integrable _).abs (ht.integrable _).abs ?_).trans
      (h.one hn (by omega) hx' hl)))
  intro σ
  change |shift x (wall n X) σ * Y σ| ≤ _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hy.unit σ)

theorem shift_price : ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {r : ℕ} {x : Site} {X : Observable},
    16*n ≤ r → x ∈ box (3*n) → IsBoundedObservable X → DependsOn X (box n : Set Site) →
    prediction (shift x X) r ≤ D * prediction X n := by
  obtain ⟨b,D,A,h⟩ := Displacement.Posterior.costs Current.bounded_twist
  refine ⟨D,h.pos,?_⟩
  filter_upwards [eventually_ge_atTop b] with n hn r x X hr hx hb hs
  exact transplant h hn hr hx ⟨hb,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
