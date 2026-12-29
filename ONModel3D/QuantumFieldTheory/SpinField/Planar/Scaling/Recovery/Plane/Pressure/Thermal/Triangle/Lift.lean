module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Vertical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Face

/-! The cubic coordinate map at a folded face is injective. Its
central edges carry exactly the edge addresses of the flat chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open StatisticalMechanics PhaseDiagram
open Seam

open XY.Current (internalBonds mem_internal)

variable {m L : ℕ+} {j : Fin 2} {n : ℕ}
    (b : Band (Gluing.flat (shape m)) j n) (c : Time (· + 1 : ZMod L.val → ZMod L.val) n)
    (hz : b.x = 0) (h₀ : (2*n : ℤ) ≤ b.y) (h₁ : b.y+2*n < m.val)

def lift (x : Site) : Point m L :=
  (c.point (x 0),cell m b.i j b.y (x j.succ) (x (other j).succ))

include h₀ h₁ in
theorem lift_injective : Set.InjOn (lift b c) (box n : Set Site) := by
  intro x hx y hy h
  have h0 := point_bound hx 0
  have h0' := point_bound hy 0
  have ht : x 0 = y 0 := c.inj h0.1 h0.2 h0'.1 h0'.2 (congrArg Prod.fst h)
  obtain ⟨hu,hv⟩ := cell_injective m b.i j b.y h₀ h₁ (point_bound hx _) (point_bound hy _)
    (point_bound hx _) (point_bound hy _) (congrArg Prod.snd h)
  funext a
  rcases axis_cases j a with rfl | rfl | rfl
  · exact ht
  · exact hu
  exact hv

include hz in
theorem lift_center {x : Site} (hx : x ∈ box n) (hu : x j.succ = 0) :
    (graph m L).Joins ((b.unfolding c).index (x,j.succ)) (lift b c x)
      (lift b c (x + Pi.single j.succ 1)) := by
  let v := x (other j).succ
  have hi : (b.cell 0 v).tile = b.i := by
    rw [b.tile,Band.side,hz]
    exact ite_eq_left (by omega)
  have ht : (b.cell 0 v).coord (other j) = b.y + v := by
    rw [b.tangent_coord 0 (point_bound hx _)]
    simp [Band.tangent,Band.reverse,hz,flip,v]
  have he : m.val ≤ (b.cell 0 v).coord j + 1 := by
    rw [b.normal_coord _ (within_zero _)]
    simp only [Band.normal,shape,hz,zero_add,le_refl,ite_true]
    omega
  let a : Point m L := (c.point (x 0),b.cell 0 v)
  obtain ⟨hs,hf⟩ := on_cut a j he
  have hc (k : Fin 2) : join j k a =
      (c.point (x 0),position m b.i j k 0 (b.y+v)) := by
    simp only [join,a,hi,ht]
  rw [hc] at hs hf
  rw [Band.index_normal]
  have hpoint : b.point c x = a := by
    simp only [Band.point,hu]
    rfl
  rw [hpoint]
  refine Or.inl ⟨hs.trans ?_,hf.trans ?_⟩
  · simp [lift,hu,cell,side,distance,v]
  simp only [lift,move_other x j.succ_ne_zero.symm,
    move_other x (transverse_ne j),cell]
  simp [side,distance,v,hu]

include hz h₀ h₁ in
theorem lift_bond (d : LatticeBond) (hd : d ∈ internalBonds (box n)) :
    ∃ e, (graph m L).Joins e (lift b c d.1) (lift b c (target d)) ∧
      (e ∈ vertical (shape m) L ↔ (b.unfolding c).index d ∈ vertical (shape m) L) ∧
      (e ∈ vertical (shape m) L → e = (b.unfolding c).index d) := by
  obtain ⟨x,a⟩ := d
  obtain ⟨hx,hy⟩ := mem_internal.mp hd
  change x + Pi.single a 1 ∈ box n at hy
  have hcut := Seam.vertical_iff b c hd
  by_cases h : (b.unfolding c).index (x,a) ∈ vertical (shape m) L
  · obtain ⟨ha,hu⟩ := hcut.mp h
    change a = j.succ at ha
    subst a
    exact ⟨_,lift_center b c hz hx (by simpa only [hz,zero_add] using hu),Iff.rfl,fun _ => rfl⟩
  suffices ∃ e ∉ vertical (shape m) L,
      (graph m L).Joins e (lift b c x) (lift b c (x + Pi.single a 1)) by
    obtain ⟨e,he,hj⟩ := this
    exact ⟨e,hj,iff_of_false he h,fun hf => (he hf).elim⟩
  have hbound : Within n (x a + 1) := by
    rw [← move_same]
    exact point_bound hy a
  rcases axis_cases j a with rfl | rfl | rfl
  · let e : Edge m L := (lift b c x,0)
    have he : e ∉ vertical (shape m) L := by
      intro h'
      obtain ⟨k,hk,_⟩ := mem_vertical.mp h'
      exact k.succ_ne_zero hk.symm
    refine ⟨e,he,Or.inl ⟨(off_cut e he).1,((off_cut e he).2).trans ?_⟩⟩
    simp only [lift,move_same,move_other x j.succ_ne_zero,move_other x (other j).succ_ne_zero]
    exact Prod.ext (c.step _ (point_bound hx _).1 hbound.2) rfl
  · have hn : x j.succ ≠ 0 := fun h' => h (hcut.mpr ⟨rfl,by simp [h',hz]⟩)
    simp only [lift,move_same,move_other x j.succ_ne_zero.symm,move_other x (transverse_ne j)]
    exact interior_normal _ b.i j h₀ h₁ (point_bound hx _) hbound hn (point_bound hx _)
  simp only [lift,move_same,move_other x (other j).succ_ne_zero.symm,
    move_other x (transverse_ne j).symm]
  exact interior_tangent _ b.i j h₀ h₁ (point_bound hx _) (point_bound hx _) hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
