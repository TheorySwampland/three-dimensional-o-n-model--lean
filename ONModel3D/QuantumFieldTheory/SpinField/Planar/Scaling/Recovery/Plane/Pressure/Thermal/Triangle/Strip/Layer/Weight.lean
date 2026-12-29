module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Layer.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer

/-! The left strip keeps every periodic transverse bond and omits
precisely the wrapping edge of each horizontal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Balance.Joint
open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open scoped Classical

private theorem internal_prod {X : Type} [Fintype X]
    (d : Double X) (n : ℕ) (j : Fin 2) (u : d.SpinTable n) :
    (∏ x : X, d.internal n j u x) = ∏ x : d.Site, d.internal n j u x.val := by
  calc
    _ = ∏ x ∈ (Finset.univ.filter fun x => d.side x = false), d.internal n j u x := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases h : d.side x = false <;> simp [Double.internal,h]
    _ = _ := Finset.prod_subtype _ (by simp) _

private theorem vertical_term (m L : ℕ+) (n : ℕ) (u : Flat.Layer n m L) (p : Flat.Section m L) :
    (strip m L).internal n 1 (stripTableEquiv n m L u) ((stripLayerIndex m L).symm p).val =
      Kernel.bond betaChi (Angular.canonical n (u p))
        (Angular.canonical n (u (p+(0,1)))) := by
  let d := strip m L
  let e := stripLayerIndex m L
  let x := e.symm p
  have hx : d.side x.val = false := x.property
  have hy : d.side (d.step 1 x.val) = false := hx
  have hs : d.step 1 x.val = (x.val.1,x.val.2+1) := by
    change (x.val.1,if d.side x.val then x.val.2-1 else x.val.2+1) = _
    rw [hx]
    rfl
  have hsource : d.origin x.val = x := Subtype.ext (d.origin_left hx)
  have htarget : d.origin (d.step 1 x.val) = e.symm (p+(0,1)) := by
    apply Subtype.ext
    rw [d.origin_left hy,hs]
    change ((e.symm p).val.1,(e.symm p).val.2+1) = (e.symm (p+(0,1))).val
    simp only [e,stripLayerIndex_symm_apply,Prod.fst_add,Prod.snd_add,add_zero]
  change d.internal n 1 (stripTableEquiv n m L u) x.val = _
  rw [Double.internal,ite_eq_left ⟨hx,hy⟩, hsource,htarget]
  change Double.bond n (u (e (e.symm p))) (u (e (e.symm (p+(0,1))))) = _
  simp only [Equiv.apply_symm_apply,Double.bond]

private theorem horizontal_term (m L : ℕ+) (n : ℕ) (u : Flat.Layer n m L) (p : Flat.Section m L) :
    (strip m L).internal n 0 (stripTableEquiv n m L u) ((stripLayerIndex m L).symm p).val =
      if p.1 = -1 then 1 else
        Kernel.bond betaChi (Angular.canonical n (u p)) (Angular.canonical n (u (p+(1,0)))) := by
  let d := strip m L
  let e := stripLayerIndex m L
  let x := e.symm p
  have hm := m.pos
  have hp : p.1.val < m.val := ZMod.val_lt p.1
  have hlast : (-1 : ZMod m.val).val = m.val-1 := by
    rw [← stripLast_cast m]
    exact ZMod.val_natCast_of_lt (stripLast m).isLt
  have hx : d.side x.val = false := x.property
  have hs : d.step 0 x.val = (((p.1.val+1 : ℕ) : ZMod (2*m:ℕ+).val),p.2) := by
    change (x.val.1+1,x.val.2) = _
    rw [show x.val = ((p.1.val : ZMod (2*m:ℕ+).val),p.2) from stripLayerIndex_symm_apply m L p,
      Nat.cast_add,Nat.cast_one]
  have hv : (d.step 0 x.val).1.val = p.1.val+1 := by
    rw [hs]
    apply ZMod.val_natCast_of_lt
    change p.1.val+1 < 2*m.val
    omega
  change d.internal n 0 (stripTableEquiv n m L u) x.val = _
  by_cases h : p.1 = -1
  · have hn : ¬ (d.side x.val = false ∧ d.side (d.step 0 x.val) = false) := by
      intro hz
      have ht := (strip_side m L _).mp hz.2
      rw [hv,h,hlast] at ht
      omega
    rw [Double.internal,ite_eq_right hn,ite_eq_left h]
  have hneq : p.1.val ≠ m.val-1 :=
    fun h' => h ((ZMod.val_injective _) (h'.trans hlast.symm))
  have hlt : p.1.val+1 < m.val := by omega
  have hy : d.side (d.step 0 x.val) = false := (strip_side m L _).mpr (hv.symm ▸ hlt)
  have hn : (p.1+1).val = p.1.val+1 := by
    rw [show p.1+1 = ((p.1.val+1 : ℕ) : ZMod m.val) by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one], ZMod.val_natCast_of_lt hlt]
  have hsource : d.origin x.val = x := Subtype.ext (d.origin_left hx)
  have htarget : d.origin (d.step 0 x.val) = e.symm (p+(1,0)) := by
    apply Subtype.ext
    rw [d.origin_left hy,hs]
    change _ = (e.symm (p+(1,0))).val
    simp only [e,stripLayerIndex_symm_apply,Prod.fst_add,Prod.snd_add,add_zero,hn]
  rw [Double.internal,ite_eq_left ⟨hx,hy⟩, hsource,htarget,ite_eq_right h]
  change Double.bond n (u (e (e.symm p))) (u (e (e.symm (p+(1,0))))) = _
  simp only [Equiv.apply_symm_apply,Double.bond]

theorem strip_weight (n : ℕ) (m L : ℕ+) (u : Flat.Layer n m L) :
    (strip m L).weight n (stripTableEquiv n m L u) = Column.Layer.weight n m L u := by
  let d := strip m L
  let e := stripLayerIndex m L
  let f (p : Flat.Section m L) :=
    Kernel.bond betaChi (Angular.canonical n (u p)) (Angular.canonical n (u (p+(1,0))))
  have hcard (A : Fintype ((strip m L).SpinTable n)) :
      @Fintype.card _ A = Fintype.card (Flat.Layer n m L) :=
    @Fintype.card_congr _ _ A inferInstance (stripTableEquiv n m L).symm
  have hh : (∏ x : d.Site, d.internal n 0 (stripTableEquiv n m L u) x.val) =
      ∏ p : Flat.Section m L, if p.1 = -1 then 1 else f p := by
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simpa only [e,Equiv.symm_apply_apply] using horizontal_term m L n u (e x)
  have hv : (∏ x : d.Site, d.internal n 1 (stripTableEquiv n m L u) x.val) =
      ∏ p : Flat.Section m L, Kernel.bond betaChi
        (Angular.canonical n (u p)) (Angular.canonical n (u (p+(0,1)))) := by
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simpa only [e,Equiv.symm_apply_apply] using vertical_term m L n u (e x)
  have hcut : (∏ p : Flat.Section m L, if p.1 = -1 then 1 else f p) =
      ∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod L.val,
        Kernel.bond betaChi (Angular.canonical n (u (a,y))) (Angular.canonical n (u (a+1,y))) := by
    rw [Fintype.prod_prod_type, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    simp only [ite_true,Finset.prod_const_one,mul_one]
    refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun y _ => ?_
    simp [f,Finset.ne_of_mem_erase ha]
  rw [Double.weight,internal_prod,internal_prod,hh,hv,hcut,Column.Layer.weight_eq_product]
  simp only [hcard]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
