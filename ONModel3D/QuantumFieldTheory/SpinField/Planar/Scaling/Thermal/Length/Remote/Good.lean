module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Mean

/-! Construction of the local jump inputs from a single intact
window. Beyond this window one needs the two-label loss bound only
on the selected remote set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Arrival (place)
open NonGaussian.Bridge (freeGraph)
open Current.Twist.Row.Jump (Good TwoLabel)
open Weak (level)
open Weak.Lower (portion)
open Ring.Patch (oneRoot)

variable {I : Type} [Fintype I] [DecidableEq I] {β : Band} {c ξ H : ℝ}
    {w z : Site} {N B L s t : ℕ} {D : Finset Site}

theorem Inner.good (h : Inner β c t) (hc : 0 < c) (ht : 1 ≤ t) (hL : 6 ≤ L)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    {π : ↥(box N) → I} {q : I → ℝ} (hq : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hp : Set.InjOn (π ∘ place N w) D) (y : I) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    Ready G q P β B s t D → TwoLabel G q P y D β ξ H z s L t →
      Good G q P β (portion B) (factor c) ξ H z D s L t y := by
  intro G P hr hl
  refine hr.good_of_pair (in_band β.property) ht hc hd hp ?_ ?_ hl
  · exact fun x hx => (coordinates (by omega) hq (hd x hx)).2.2
  · exact fun x hx v hv => h.pair hL he hq (hd x hx) (hd v hv)

theorem Inner.ordinary (h : Inner β c t) (hc : 0 < c) (ht : 1 ≤ t) (hL : 6 ≤ L)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    {q : ↥(box N) → ℝ} (hq : Linear.Clear q (w+z) (L*t)) (y : ↥(box N)) :
    let G := freeGraph (in_band β.property).1.le (box N)
    let P := place N w
    Ready G q P β B s t D → TwoLabel G q P y D β ξ H z s L t →
      Good G q P β (portion B) (factor c) ξ H z D s L t y := by
  refine h.good (π := id) (q := q) hc ht hL he hd hq ?_ y
  intro x hx v hv heq
  have hh := congrArg Subtype.val heq
  change (place N w x).val = (place N w v).val at hh
  have hp : 3 ≤ L := by omega
  rw [(coordinates (π := id) (q := q) hp hq (hd x hx)).1,
    (coordinates (π := id) (q := q) hp hq (hd v hv)).1] at hh
  exact add_left_cancel hh

theorem Inner.identified (h : Inner β c t) (hc : 0 < c) (ht : 1 ≤ t) (hL : 6 ≤ L)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    {R : Finset ↥(box N)} (hs : ∀ u ∈ box (3*s), ∀ x ∈ R, x.val ≠ w+u)
    {q : Option ↥(box N) → ℝ}
    (hq : Linear.Clear (q ∘ oneRoot R) (w+z) (L*t)) (y : Option ↥(box N)) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
    let P := oneRoot R ∘ place N w
    Ready G q P β B s t D → TwoLabel G q P y D β ξ H z s L t →
      Good G q P β (portion B) (factor c) ξ H z D s L t y := by
  intro G P hr hl
  refine h.good hc ht hL he hd hq ?_ y hr hl
  have hv (x : Site) (hx : x ∈ D) :
      (place N w x).val = w+x := (coordinates (by omega) hq (hd x hx)).1
  have hu (x : Site) (hx : x ∈ D) : P x = some (place N w x) :=
    ite_eq_right (fun hm => hs x (hr.inside hx) _ hm (hv x hx))
  intro x hx v hv' heq
  change P x = P v at heq
  rw [hu x hx,hu v hv',Option.some.injEq] at heq
  have hh := congrArg Subtype.val heq
  rw [hv x hx,hv v hv'] at hh
  exact add_left_cancel hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
