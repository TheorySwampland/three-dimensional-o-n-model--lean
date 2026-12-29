module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Time

/-! A cover piece of a vertical seam fixes the normal coordinate at the seam.
Its two free coordinates are the transverse site and the ordinary clock. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

namespace Band

variable {I : Type} {D : Shape I} {L : ℕ+}

def vertical (s : Gluing D) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) (hp : p.Vertical) (hr : 0 < p.r)
    (hs : ∀ i j, 16*p.r ≤ (D i j).val) : Band s j (4*p.r) where
  i := i
  x := 0
  y := p.x
  lower := by have h := hs i j; omega
  upper := by have h := hs (s.across j i) j; omega
  span := by have h := hs i j; omega
  bottom := by have h := (hp hr).1; omega
  top := by have h := (hp hr).2; omega

theorem vertical_covers (s : Gluing D) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) (hp : p.Vertical) (hr : 0 < p.r)
    (hs : ∀ i j, 16*p.r ≤ (D i j).val) (h : 2*(4*p.r) < L.val)
    (c : Cell D) (z : ZMod L.val) (hci : c.tile = i)
    (hlast : ((D c.tile j).val : ℤ) ≤ c.coord j + 1)
    (hc : p.Covers ((c.coord (other j)).toNat,z.val)) :
    ∃ u v, Within p.r u ∧ Within p.r v ∧ (vertical s i j p hp hr hs).cell 0 v = c ∧
      (Time.single L h p.y).point u = z := by
  let b := vertical s i j p hp hr hs
  let u : ℤ := (z.val : ℤ) - p.y
  let v : ℤ := c.coord (other j) - p.x
  have htan := Int.toNat_of_nonneg (c.valid (other j)).1
  rcases hc with ⟨hx,hx',hy,hy'⟩
  have hu : Within p.r u := by unfold Within u; omega
  have hv : Within p.r v := by unfold Within v; omega
  have hv' : Within (4*p.r) v := by unfold Within at *; omega
  refine ⟨u,v,hu,hv,Cell.ext_axis j ?_ ?_ ?_,?_⟩
  · rw [b.tile]
    exact hci.symm
  · rw [b.normal_coord _ (within_zero _)]
    change ((D i j).val : ℤ) - 1 + (0 + 0) = c.coord j
    have hb := (c.valid j).2
    rw [hci] at hlast hb
    omega
  · rw [b.tangent_coord _ hv']
    change (p.x : ℤ) + v = c.coord (other j)
    dsimp [v]
    omega
  · change (p.y : ZMod L.val) + (u : ZMod L.val) = z
    dsimp [u]
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
      add_comm,sub_add_cancel]

theorem vertical_at_cut (s s' : Gluing D) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) (hp : p.Vertical) (hr : 0 < p.r)
    (hs : ∀ i j, 16*p.r ≤ (D i j).val) {u : ℤ}
    (hu : (vertical s i j p hp hr hs).x + u = 0) (v : ℤ) :
    (vertical s' i j p hp hr hs).cell u v = (vertical s i j p hp hr hs).cell u v := by
  change 0 + u = 0 at hu
  have he : u = 0 := by omega
  subst u
  rfl

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
