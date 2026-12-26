module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Basic

/-! The separation of the original labels persists after doubling
the words and the fields. Opposite sides use the sum of their two
gaps, with one mesh unit allowed for rounding the wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica
open Free (Dose Legs mirrorLegs)
open Harmonic.Spatial (point unit)

variable {K : Type} {w : Wall} {n : ℕ} {r : K → ℝ} {D : K → Zone} {δ : ℝ} {P N : Legs}

theorem Wall.Clear.inside (he : w.Clear n r D δ P N) (hn : unit n ≤ δ) :
    Ring.inside (side w.axis (w.height n) w.above) P N :=
  ⟨fun x hx => w.mem_side (hn.trans (he.gap x (List.mem_append_left _ hx))),
   fun y hy => w.mem_side (hn.trans (he.gap y (List.mem_append_right _ hy)))⟩

theorem Wall.Clear.twin_plain (he : w.Clear n r D δ P N) (hn : unit n ≤ δ)
    (i : Bool × Site) (hi : i ∈ mirrorLegs w.axis (w.height n) N ++ P)
    (l : Bool × Site) (hl : l ∈ mirrorLegs w.axis (w.height n) P ++ N)
    (hil : i.1 = l.1) : δ ≤ dist (point n i.2) (point n l.2) := by
  have cross (x : Bool × Site) (hx : x ∈ P ++ N) (y : Bool × Site) (hy : y ∈ P ++ N) :
      δ ≤ dist (point n (w.flip n x.2)) (point n y.2) := by
    refine le_trans ?_ (w.dist_cross n _ _)
    linarith only [he.gap x hx, he.gap y hy, hn]
  rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    change δ ≤ dist (point n (w.flip n x.2)) (point n (w.flip n y.2))
    rw [w.dist_flip, dist_comm]
    exact he.plain y hy x hx hil.symm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact cross x (List.mem_append_right _ hx) l (List.mem_append_right _ hl)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    rw [dist_comm]
    exact cross y (List.mem_append_left _ hy) i (List.mem_append_left _ hi)
  · exact he.plain i hi l hl hil

private theorem Wall.Clear.either_side (he : w.Clear n r D δ P N)
    (hw : w.shelters r D) (hr : ∀ j, 0 < r j) (hδ : 0 < δ) (hn : unit n ≤ δ / 2)
    (i : Bool × Site) (hi : i ∈ P ++ N) (j : K) (y : Site) (hy : point n y ∈ (D j).region) :
    max (δ / 4) (r j / 4) ≤ dist (point n i.2) (point n y) ∧
    max (δ / 4) (r j / 4) ≤ dist (point n (w.flip n i.2)) (point n y) := by
  refine ⟨(max_le_max (by linarith only [hδ] : δ / 4 ≤ δ) le_rfl).trans
    (he.away i hi j _ hy), le_trans ?_ (w.dist_cross n _ _)⟩
  apply max_le <;> linarith only [he.gap i hi, hw j _ hy, hr j, hδ, hn]

/-- An active site of the doubled field is either an original active
site or the reflection of one. No assumption on its sign is needed. -/
theorem Wall.Clear.twin_away (he : w.Clear n r D δ P N)
    (hw : w.shelters r D) (hr : ∀ j, 0 < r j) (hδ : 0 < δ) (hn : unit n ≤ δ / 2)
    {f : K → Dose} (ha : ∀ j x, |f| j x ≠ 0 → point n x ∈ (D j).region)
    {A B : Legs} (hA : ∀ i ∈ A, i ∈ P ++ N) (hB : ∀ i ∈ B, i ∈ P ++ N)
    (i : Bool × Site) (hi : i ∈ mirrorLegs w.axis (w.height n) A ++ B)
    (j : K) (x : Site) (hx : |Layer.twin w.axis (w.height n) f| j x ≠ 0) :
    max (δ / 4) (r j / 4) ≤ dist (point n i.2) (point n x) := by
  have hh (a : Bool × Site) (ha' : a ∈ P ++ N) :
      max (δ / 4) (r j / 4) ≤ dist (point n a.2) (point n x) ∧
      max (δ / 4) (r j / 4) ≤ dist (point n (w.flip n a.2)) (point n x) := by
    have hd := he.either_side hw hr hδ hn a ha' j
    by_cases h : f j x = 0
    · have hne : f j (w.flip n x) ≠ 0 := by
        intro h'
        apply hx
        change |Layer.twin w.axis (w.height n) f j x| = 0
        rw [Layer.twin_apply, h, add_zero]
        exact abs_eq_zero.mpr h'
      have ht := hd (w.flip n x) (ha j _ (abs_ne_zero.mpr hne))
      rw [w.dist_flip] at ht
      refine ⟨ht.2, ?_⟩
      rw [← w.dist_flip n (w.flip n a.2) x, w.flip_flip]
      exact ht.1
    · exact hd x (ha j _ (abs_ne_zero.mpr h))
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hi
    exact (hh a (hA a ha')).2
  · exact (hh i (hB i hi)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
