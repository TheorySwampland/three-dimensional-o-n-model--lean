module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate

/-! Uniform window comparisons in physical coordinates. The
amplitudes may shrink arbitrarily between the start of the path
and the time of observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Arrival (place place_eq)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open Ring.Patch (oneRoot)
open Weak (zone zone_mem center_norm right mergedGraph sample)

variable {β : ℝ} {s N i H r t : ℕ} {z : Site}

theorem clear (hb : β ∈ Set.Ioc 0 betaChi) {p q : ↥(box N) → ℝ}
    (hp : Linear.Clear p z t) (ht : 3*r ≤ t) (hq : q ≤ p)
    (u : Site) (hu : u ∈ box (3*r)) (v : Site) (hv : v ∈ box (3*r)) :
    response (freeGraph hb.1.le (box N)) q (place N z u) (place N z v) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u) :=
  free hb (fun w hw => place_eq hp.room w (Critical.Cut.box_subset ht hw)) (hq.trans hp.upper) u hu v hv

theorem ordinary (hb : β ∈ Set.Ioc 0 betaChi) (hN : 43*s ≤ N) (hz : z ∈ zone s r)
    {q : ↥(box N) → ℝ} (hq : q ≤ 1)
    (u : Site) (hu : u ∈ box (3*r)) (v : Site) (hv : v ∈ box (3*r)) :
    response (freeGraph hb.1.le (box N)) q
      (place N (Wire.center s) (z+u)) (place N (Wire.center s) (z+v)) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u) := by
  have he (x : Site) (hx : x ∈ box (3*s)) : Wire.center s + x ∈ box N := by
    refine Critical.Cut.box_subset hN (mem_box_norm.mpr ((norm_add_le _ _).trans ?_))
    have hh := mem_box_norm.mp hx
    rw [center_norm]
    push_cast at hh ⊢
    linarith only [hh]
  refine free hb (P := fun w => place N (Wire.center s) (z+w))
    (z := Wire.center s + z) ?_ hq u hu v hv
  intro w hw
  rw [place_eq he _ (zone_mem hz hw),add_assoc]

theorem Cover.identified (h : Cover H) (hH : 1 ≤ H) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hi : Weak.Peak β i) {S : Finset ↥(box N)}
    (hp : ∀ u ∈ box (3*2^i), z+u ∈ box N)
    (hs : ∀ u ∈ box (3*2^i), ∀ x ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (z+u)‖)
    {q : Option ↥(box N) → ℝ} (hq : q ≤ 1)
    (u : Site) (hu : u ∈ box (3*2^i)) (v : Site) (hv : v ∈ box (3*2^i)) :
    response (Ring.identify (freeGraph (in_band hb).1.le (box N)) (oneRoot S)) q
      ((oneRoot S ∘ place N z) u) ((oneRoot S ∘ place N z) v) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u) := by
  have hd (w : Site) (hw : w ∈ box (3*2^i)) (x : ↥(box N)) (hx : x ∈ S) :
      (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (place N z w).val‖ := by
    rw [place_eq hp _ hw]
    exact hs w hw x hx
  have hw (w : Site) (hm : w ∈ box (3*2^i)) :
      (oneRoot S ∘ place N z) w = some (place N z w) := by
    refine ite_eq_right ?_
    intro he
    have hh := hd w hm _ he
    rw [sub_self,norm_zero,mul_zero] at hh
    exact (show (0:ℝ) < ↑(H*2^i:ℕ) by positivity).not_ge hh
  rw [hw u hu,hw v hv]
  exact h β hb i hi N S z _ (place_eq hp) hd q hq u hu v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
