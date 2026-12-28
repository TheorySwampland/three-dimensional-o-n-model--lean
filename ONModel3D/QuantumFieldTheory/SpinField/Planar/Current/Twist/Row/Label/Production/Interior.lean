module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import Mathlib.Tactic.Abel

/-! A clear neighborhood about the tile retains half of each
actual two-point value. The enlargement is geometric and fixed
before the temperature, the history or the number of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open NonGaussian NonGaussian.Bridge NonGaussian.Threshold
open StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Arrival (place cube)
open Jump (tile mem_tile)
open Critical (mem_box_norm)

variable {t L N : ℕ} {w z x y : Site} {β : Band}

theorem close (h : x ∈ tile t z) : x ∈ tile (2*t) z :=
  mem_tile.mpr (Critical.Cut.box_subset (by omega) (mem_tile.mp h))

theorem inner :
    ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ β : Band, ∀ t ≥ 1,
      24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t) := by
  obtain ⟨B,hB,h⟩ := Interior.enlargement
  refine ⟨2*B,by omega,?_⟩
  intro L hL β t ht
  rw [show 18*t = 9*(2*t) by omega]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (24:ℝ)))
    (h B le_rfl β (in_band β.property) (2*t) (by omega))
  exact (Return.Active.band β).regular.axial_antitone
    ((show B*(2*t) = 2*B*t by ring).le.trans (Nat.mul_le_mul_right t hL))

theorem lower {q : ↥(box N) → ℝ} (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    (hc : Linear.Clear q (w+z) (L*t)) (hx : x ∈ tile t z) (hy : y ∈ tile t z) :
    twoPoint (XY.freeState β) (x-y) / 2 ≤
      response (freeGraph (in_band β.property).1.le (box N)) q (place N w x) (place N w y) := by
  obtain ⟨h₁,h₂,_⟩ := Remote.tile_point (q := q) (π := id) hL hc (close hx)
  obtain ⟨h₃,h₄,_⟩ := Remote.tile_point (q := q) (π := id) hL hc (close hy)
  have hs : 6*(2*t) ≤ L*t := by have := Nat.mul_le_mul_right t hL; omega
  have hu := Interior.residual (in_band β.property) hc _ _ h₄ h₂ hs
  rw [h₁,h₃,add_sub_add_left_eq_sub,response_comm] at hu
  have ht := Critical.sub_mem_double_box (mem_tile.mp hx) (mem_tile.mp hy)
  rw [sub_sub_sub_cancel_right] at ht
  have hl : axial (XY.freeState β) (18*t) ≤ spinTwoPoint (XY.freeState β) (x-y) :=
    (Return.Active.band β).magnetic_order.axis_le ((Charge.Cube.l1_le ht).trans (by omega))
  change spinTwoPoint (XY.freeState β) (x-y) / 2 ≤ _
  change spinTwoPoint (XY.freeState β) (x-y) ≤
    response (freeGraph (in_band β.property).1.le (box N)) q (place N w x) (place N w y) +
      12 * axial (XY.freeState β) (L*t) at hu
  linarith only [hl,hd,hu]

theorem lower_identified {I : Type} [Fintype I] {q : I → ℝ} (π : ↥(box N) → I)
    (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    (hc : Linear.Clear (q ∘ π) (w+z) (L*t)) (hx : x ∈ tile t z) (hy : y ∈ tile t z) :
    twoPoint (XY.freeState β) (x-y) / 2 ≤
      response (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
        (π (place N w x)) (π (place N w y)) :=
  (lower hL hd hc hx hy).trans (Weak.Lower.contracted _ π q _ _)

open StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)

variable {P : Side} {o : Cube P} {q : Cube P → ℝ}

theorem local_place (hL : 12 ≤ L) (hx : x ∈ tile t z) :
    Region.place (Region.place o z) (place (L*t) (-z) x).val = Region.place o x := by
  have hc : Linear.Clear (1 : ↥(box (L*t)) → ℝ) (-z+z) (L*t) :=
    ⟨zero_le_one,le_rfl,fun u hu => by simpa using hu,fun _ _ => rfl⟩
  have he := (Remote.tile_point (q := 1) (π := id) hL hc (close hx)).1
  rw [he,← Region.place_add,show -z+x+z = x by abel]

theorem periodic_lower (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState betaChi) (L*t) ≤ axial (XY.freeState betaChi) (18*t))
    (hp : 2*(L*t) < P.val) (hq : Fresh (ball (L*t) (Region.place o z)) q)
    (hx : x ∈ tile t z) (hy : y ∈ tile t z) :
    twoPoint (XY.freeState betaChi) (x-y) / 2 ≤
      response (Region.graph P) q (Region.place o x) (Region.place o y) := by
  have hc : Linear.Clear (1 : ↥(box (L*t)) → ℝ) (-z+z) (L*t) :=
    ⟨zero_le_one,le_rfl,fun u hu => by simpa using hu,fun _ _ => rfl⟩
  refine (lower (β := Label.critical) hL hd hc hx hy).trans ?_
  have hu := Region.embed hp hq (place (L*t) (-z) x) (place (L*t) (-z) y)
  have hi : ∀ i ∈ tile t z,
      Region.place (Region.place o z) (place (L*t) (-z) i).val = Region.place o i :=
    fun i hi => local_place hL hi
  rw [hi x hx,hi y hy] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
