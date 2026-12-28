module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Lattice
import Mathlib.Tactic.Abel

/-! The full finite-word test for a clear free box and for all
translated tiles on a sufficiently large periodic cube. The two-point
lower bound also holds on every identified graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Arrival (place)
open Jump (tile mem_tile)
open Moment (WordBound Bulk)

variable {t L N m : ℕ} {β : Band} {w z : Site}

theorem bulk {I : Type} [Fintype I] [DecidableEq I] {π : ↥(box N) → I} {q : I → ℝ}
    (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    (hc : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hw : WordBound (XY.freeState β)
      (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
      (π ∘ place N w) (tile t z) (2*m+8)) :
    Bulk (XY.freeState β)
      (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
      (π ∘ place N w) (tile t z) m :=
  hw.bulk (fun _ hx => (Remote.tile_point hL hc (close hx)).2.2)
    (fun _ hx _ hy => lower_identified π hL hd hc hx hy)

theorem free_bulk {q : ↥(box N) → ℝ} (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    (hc : Linear.Clear q (w+z) (L*t)) :
    Bulk (XY.freeState β) (freeGraph (in_band β.property).1.le (box N)) q
      (place N w) (tile t z) m := by
  have he (x : Site) (h : x ∈ tile t z) : (place N w x).val = w+x :=
    (Remote.tile_point (q := q) (π := id) hL hc (close h)).1
  refine bulk (π := id) (q := q) hL hd hc ?_
  intro X Y _ _ hx hy
  exact (free_word (β := β) hc.upper (place N w) w X Y (fun x h => he x (hx x h))
    (fun y h => he y (hy y h))).trans (le_mul_of_one_le_left
      ((Return.Active.band β).corr_nonneg _) one_le_two)

theorem words (t m : ℕ) :
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ), q ≤ 1 →
      WordBound (XY.freeState betaChi) (Region.graph P) q (Region.place o) (tile t z) m := by
  filter_upwards [Periodic.eventual_words (box (3*t)) m] with P hP o z q hq X Y hxy hn hx hy
  let g := fun v : Site => -z+v
  have aux {X : List Site} (hx : ∀ x ∈ X, x ∈ tile t z) :
      ∀ x ∈ X.map g, x ∈ box (3*t) := by
    intro v hv
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hv
    rw [show g x = x-z by unfold g; abel]
    exact mem_tile.mp (hx _ h)
  have he := hP (X.map g) (by rwa [List.length_map]) (aux hx)
    (Y.map g) (by rw [List.length_map,← hxy]; exact hn) (aux hy)
    (by rwa [List.length_map,List.length_map]) (Region.place o z) q hq
  have hg : Region.place (Region.place o z) ∘ g = Region.place o := by
    funext x
    rw [Function.comp_apply,← Region.place_add,show g x + z = x by unfold g; abel]
  rw [List.map_map,List.map_map,hg,← relabel_labels g X,← relabel_labels g Y,← map_div] at he
  exact he.trans_eq (congrArg (fun x : ℝ => 2*x) (free_shift Label.critical (-z) _))

theorem periodic_bulk (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState betaChi) (L*t) ≤ axial (XY.freeState betaChi) (18*t))
    (m : ℕ) :
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q →
      Bulk (XY.freeState betaChi) (Region.graph P) q (Region.place o) (tile t z) m := by
  filter_upwards [words t (2*m+8),
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(L*t)))]
    with P hw hp o z q hq
  refine (hw o z q hq.2.1).bulk ?_ (fun _ hx _ hy => periodic_lower hL hd hp hq hx hy)
  intro x hx
  apply hq.2.2
  rw [← local_place (o := o) hL hx]
  exact Region.place_mem hp _ (place (L*t) (-z) x).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
