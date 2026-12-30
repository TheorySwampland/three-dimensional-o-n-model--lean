module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Layer.Index

/-! Read a thermal open column as a relabeled side of the doubled strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance (reflected)
open Planar.Recovery.Plane.Balance.Joint
open scoped MatrixOrder Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Triangle renaming strip → stripBoard
open scoped Classical Kronecker

private theorem internal_prod {X : Type} [Fintype X]
    (d : Double X) (n : ℕ) (j : Fin 2) (u : d.SpinTable n) :
    (∏ x : X, Strip.Board.Double.internal β d n j u x) = ∏ x : d.Site, Strip.Board.Double.internal β d n j u x.val := by
  calc
    _ = ∏ x ∈ (Finset.univ.filter fun x => d.side x = false), Strip.Board.Double.internal β d n j u x := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases h : d.side x = false <;> simp [Strip.Board.Double.internal,h]
    _ = _ := Finset.prod_subtype _ (by simp) _

private theorem vertical_term (m L : ℕ+) (n : ℕ) (u : Flat.Layer n m L) (p : Strip.Flat.Section m L) :
    Strip.Board.Double.internal β (stripBoard m L) n 1 (stripTableEquiv n m L u) ((stripLayerIndex m L).symm p).val =
      Kernel.bond (β : ℝ) (Angular.canonical n (u p))
        (Angular.canonical n (u (p+(0,1)))) := by
  let d := stripBoard m L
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
  change Strip.Board.Double.internal β d n 1 (stripTableEquiv n m L u) x.val = _
  rw [Strip.Board.Double.internal,ite_eq_left ⟨hx,hy⟩, hsource,htarget]
  change Strip.Board.Double.bond β n (u (e (e.symm p))) (u (e (e.symm (p+(0,1))))) = _
  simp only [Equiv.apply_symm_apply,Strip.Board.Double.bond]

private theorem horizontal_term (m L : ℕ+) (n : ℕ) (u : Flat.Layer n m L) (p : Strip.Flat.Section m L) :
    Strip.Board.Double.internal β (stripBoard m L) n 0 (stripTableEquiv n m L u) ((stripLayerIndex m L).symm p).val =
      if p.1 = -1 then 1 else
        Kernel.bond (β : ℝ) (Angular.canonical n (u p)) (Angular.canonical n (u (p+(1,0)))) := by
  let d := stripBoard m L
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
  change Strip.Board.Double.internal β d n 0 (stripTableEquiv n m L u) x.val = _
  by_cases h : p.1 = -1
  · have hn : ¬ (d.side x.val = false ∧ d.side (d.step 0 x.val) = false) := by
      intro hz
      have ht := (strip_side m L _).mp hz.2
      rw [hv,h,hlast] at ht
      omega
    rw [Strip.Board.Double.internal,ite_eq_right hn,ite_eq_left h]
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
  rw [Strip.Board.Double.internal,ite_eq_left ⟨hx,hy⟩, hsource,htarget,ite_eq_right h]
  change Strip.Board.Double.bond β n (u (e (e.symm p))) (u (e (e.symm (p+(1,0))))) = _
  simp only [Equiv.apply_symm_apply,Strip.Board.Double.bond]

theorem strip_weight (n : ℕ) (m L : ℕ+) (u : Flat.Layer n m L) :
    Strip.Board.Double.weight β (stripBoard m L) n (stripTableEquiv n m L u) = Strip.Column.Layer.weight β n m L u := by
  let d := stripBoard m L
  let e := stripLayerIndex m L
  let f (p : Strip.Flat.Section m L) :=
    Kernel.bond (β : ℝ) (Angular.canonical n (u p)) (Angular.canonical n (u (p+(1,0))))
  have hcard (A : Fintype ((stripBoard m L).SpinTable n)) :
      @Fintype.card _ A = Fintype.card (Flat.Layer n m L) :=
    @Fintype.card_congr _ _ A inferInstance (stripTableEquiv n m L).symm
  have hh : (∏ x : d.Site, Strip.Board.Double.internal β d n 0 (stripTableEquiv n m L u) x.val) =
      ∏ p : Strip.Flat.Section m L, if p.1 = -1 then 1 else f p := by
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simpa only [e,Equiv.symm_apply_apply] using horizontal_term β m L n u (e x)
  have hv : (∏ x : d.Site, Strip.Board.Double.internal β d n 1 (stripTableEquiv n m L u) x.val) =
      ∏ p : Strip.Flat.Section m L, Kernel.bond (β : ℝ)
        (Angular.canonical n (u p)) (Angular.canonical n (u (p+(0,1)))) := by
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simpa only [e,Equiv.symm_apply_apply] using vertical_term β m L n u (e x)
  have hcut : (∏ p : Strip.Flat.Section m L, if p.1 = -1 then 1 else f p) =
      ∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod L.val,
        Kernel.bond (β : ℝ) (Angular.canonical n (u (a,y))) (Angular.canonical n (u (a+1,y))) := by
    rw [Fintype.prod_prod_type, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    simp only [ite_true,Finset.prod_const_one,mul_one]
    refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun y _ => ?_
    simp [f,Finset.ne_of_mem_erase ha]
  rw [Strip.Board.Double.weight,internal_prod,internal_prod,hh,hv,hcut,Strip.Column.Layer.weight_eq_product]
  simp only [hcard]

private theorem strip_legs (n : ℕ) (m L : ℕ+) (u v : Flat.Layer n m L) :
    Strip.Board.Layer.legs β n (stripTableEquiv n m L u) (stripTableEquiv n m L v) = Strip.Board.Layer.legs β n u v := by
  unfold Strip.Board.Layer.legs
  exact Fintype.prod_equiv (stripLayerIndex m L) _ _ fun _ => rfl

private theorem strip_mark_legs (n : ℕ) (m L : ℕ+) (u : Flat.Layer n m L) (a : Column.Layer.Face n L) :
    Strip.Board.Layer.openLegs β n ((stripBoard m L).bind 1) ((stripBoard m L).bind 0)
      (stripTableEquiv n m L u) (stripMarkEquiv n m L a) =
      Strip.Board.Layer.legs β n (u ∘ Column.Layer.bind m L) a := by
  have : IsEmpty ((stripBoard m L).Cut 1) := ⟨fun x => (stripCutOne m L x).elim⟩
  unfold Strip.Board.Layer.openLegs Strip.Board.Layer.legs
  rw [Fintype.prod_empty,one_mul]
  refine Fintype.prod_equiv (stripFaceIndex m L) _ _ fun x => ?_
  change Strip.Board.Layer.gram β n (u (stripLayerIndex m L ((stripBoard m L).bind 0 x)))
      (a (stripFaceIndex m L x)) =
    Strip.Board.Layer.gram β n (u (Column.Layer.bind m L (stripFaceIndex m L x))) (a (stripFaceIndex m L x))
  rw [strip_bind_index]

set_option maxHeartbeats 600000 in
theorem strip_layer (n : ℕ) (m L : ℕ+) (a : Column.Layer.Face n L) :
    Strip.Column.Layer.layer β n m L a =
      (Strip.Board.Double.layer β (stripBoard m L) n (stripMarkEquiv n m L a)).submatrix
        (stripTableEquiv n m L) (stripTableEquiv n m L) := by
  apply _root_.Matrix.ext
  intro u v
  let f (w : Flat.Layer n m L) : ℝ :=
    Strip.Column.Layer.weight β n m L w * Strip.Board.Layer.legs β n (w ∘ Column.Layer.bind m L) a *
      Strip.Board.Layer.legs β n w u * Strip.Board.Layer.legs β n w v
  let g (w : (stripBoard m L).SpinTable n) : ℝ :=
    Strip.Board.Double.weight β (stripBoard m L) n w *
      Strip.Board.Layer.openLegs β n ((stripBoard m L).bind 1) ((stripBoard m L).bind 0) w (stripMarkEquiv n m L a) *
      Strip.Board.Layer.legs β n w (stripTableEquiv n m L u) * Strip.Board.Layer.legs β n w (stripTableEquiv n m L v)
  calc
    _ = ∑ w, f w := by
      simp only [Strip.Column.Layer.layer,Layer.layer,_root_.Matrix.of_apply]
      exact Finset.sum_congr (by ext; simp only [Finset.mem_univ]) (fun _ _ => rfl)
    _ = ∑ w, g w := by
      refine Fintype.sum_equiv (stripTableEquiv n m L) f g fun w => ?_
      unfold f g
      rw [strip_weight,strip_mark_legs,strip_legs,strip_legs]
    _ = _ := by
      simp only [_root_.Matrix.submatrix_apply,Strip.Board.Double.layer,Layer.layer,_root_.Matrix.of_apply]
      exact Finset.sum_congr (by ext; simp only [Finset.mem_univ]) (fun _ _ => rfl)

theorem strip_reflected (n : ℕ) (m L : ℕ+) :
    reflected (Strip.Column.Layer.layer β n m L) =
      _root_.Matrix.reindex ((stripTableEquiv n m L).prodCongr (stripTableEquiv n m L)).symm
        ((stripTableEquiv n m L).prodCongr (stripTableEquiv n m L)).symm
        (reflected (Strip.Board.Double.layer β (stripBoard m L) n)) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp only [reflected,_root_.Matrix.reindex_apply,_root_.Matrix.submatrix_apply,
    Equiv.symm_symm,Equiv.prodCongr_apply,_root_.Matrix.sum_apply,_root_.Matrix.kronecker_apply]
  refine Fintype.sum_equiv (stripMarkEquiv n m L) _ _ fun a => ?_
  rw [strip_layer]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
