module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Height.Sweep
public import UniqueCFT.Geometry.Polygon.RadialSupport
public import UniqueCFT.Entropy.Inner.Radial.Weight
public import UniqueCFT.Entropy.Inner.Polygon.Arc
public import UniqueCFT.Entropy.TubeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The disk at the incenter and the rounded polygon have the same
open vertical projection. Compare their horizontal increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q r u D : ℝ} {A B C : Set ℂ}

open Metric

private theorem disk_in_polygon (hn : 2 ≤ n) (hr : 0 < r) (hq : r < q) :
    ball (-(radialVertex n q r)) q ⊆ rounded n (side n q r) r := by
  intro z hz
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hz
  have hc : z + radialVertex n q r ∈ centered n q r := by
    apply (centered_iff_support hn hr hq.le).mpr
    intro k θ hθ
    refine ((support_le _ _).trans_lt hz).trans_le ?_
    have hw := mul_nonneg (sub_nonneg.mpr hq.le) (radialWeight_nonneg hn hθ)
    rw [radialWeight] at hw
    rw [support_apply,radialVertex]
    linarith only [hw]
  change z + radialVertex n q r - radialVertex n q r ∈ rounded _ _ _ at hc
  rwa [add_sub_cancel_right] at hc

private theorem disk_fiber (hn : 2 ≤ n) :
    Complex.im '' rounded n (side n q r) r ⊆ Complex.im '' ball (-(radialVertex n q r)) q := by
  rintro _ ⟨z,hz,rfl⟩
  have hh := rounded_height hn hz
  let v := radialVertex n q r
  let y := z.im + (q-r)
  refine ⟨(y:ℂ)*Complex.I - v,?_,?_⟩
  · rw [mem_ball,dist_eq_norm,sub_neg_eq_add,sub_add_cancel,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_lt]
    unfold y
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  simp [v,y,radialVertex]

private theorem disk_extension (hs : StripEntropy S M) (c : ℂ) (q : ℝ) (hu : 0 ≤ u) :
    elongated S (ball c q) u = Sweep.cost S q u := by
  apply average_translate hs.translate (window_tube q 0 u)
    (window_extend (window_ball c q) isOpen_ball 0 u) (-c)
  intro z
  rw [mem_tube_iff_exists hu]
  simp only [UniqueCFT.Geometry.Polygon.extend,mem_ofPred_eq,mem_ball,dist_eq_norm]
  apply exists_congr
  intro t
  rw [show -c + z - (t:ℂ) = z - (t:ℂ) - c by ring]

theorem height (hs : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r < q) (hu : 0 ≤ u) :
    let A := rounded n (side n q r) r
    elongated S A u - elongated S A 0 ≤ Sweep.cost S q u - Sweep.diskCost S q := by
  let c := -radialVertex n q r
  refine (same_height hs hu (window_ball c q) isOpen_ball (convex_ball c q)
    (window_rounded _ _ _) (open_rounded _ _ _) (convex_rounded _ _ _)
    (disk_in_polygon hn hr hq) (disk_fiber hn)).trans_eq ?_
  rw [disk_extension hs c q hu,disk_extension hs c q le_rfl, cost_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
