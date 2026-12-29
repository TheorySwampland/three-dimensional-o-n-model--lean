module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Piece

/-! Local surgery charts for pieces of a temporal seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam

open StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)

variable {I : Type} [Fintype I] {D : Shape I}

private theorem cut_of_index {s : Gluing D} {j : Fin 2} {n : ℕ} (a : Band s j n)
    (L : ℕ+) (h : 2*n < L.val) (b c : Bool) (e : ↥(internalBonds (box n))) :
    (a.unfolding (Time.double L h b c)).chart.edge e ∈ temporal D L ↔
      e.val.2 = 0 ∧ e.val.1 0 = 0 := by
  obtain ⟨⟨x,d⟩,he⟩ := e
  change (a.unfolding (Time.double L h b c)).index (x,d) ∈ temporal D L ↔ d = 0 ∧ x 0 = 0
  by_cases hd : d = 0
  · subst d
    rw [a.index_time,mem_temporal]
    change ((0 : Fin 3) = 0 ∧ ((Time.double L h b c).point (x 0)).2 + 1 = 0) ↔
      (0 : Fin 3) = 0 ∧ x 0 = 0
    have hx := point_bound (mem_internal.mp he).1 0
    simp only [true_and]
    exact Time.double_last L h b c hx.1 hx.2
  · rw [mem_temporal]
    simp only [Unfolding.index,hd,false_and]

theorem temporal_piece [DecidableEq I] (D : Shape I) (s : Gluing D) (L : ℕ+)
    (b : Bool) (i : I) (p : Piece (D i 0).val (D i 1).val) (hp : p.Temporal)
    (hr : 0 < p.r) (hs : ∀ i j, 16*p.r ≤ (D i j).val) (hL : 16*p.r ≤ L.val) :
    Network.SurgeryPiece
      (period (Clock.next L false) (s.step 0) (s.step 1))
      (period (Clock.next L true) (s.step 0) (s.step 1))
      (temporal D L) (panel D L b i p) := by
  have h : 2*(4*p.r) < L.val := by omega
  have hn : 0 < 4*p.r := by omega
  obtain ⟨j,a,hcover⟩ := Band.of_temporal_piece s i p hp hr hs
  let c (twist : Bool) := Time.double L h b twist
  let A := (a.unfolding (c false)).chart
  let B := (a.unfolding (c true)).chart
  have hcut (twist : Bool) (e : ↥(internalBonds (box (4*p.r)))) :
      (a.unfolding (c twist)).chart.edge e ∈ temporal D L ↔ e.val.2 = 0 ∧ e.val.1 0 = 0 :=
    cut_of_index a L h b twist e
  refine Or.inr ⟨p.r,hr,A,B,a.sealed _ hn (Clock.next_injective L false),
    a.sealed _ hn (Clock.next_injective L true),?_,?_,?_⟩
  · intro e
    exact (hcut false e).trans (hcut true e).symm
  · intro e he
    obtain ⟨⟨x,d⟩,hx⟩ := e
    obtain ⟨hd,ht⟩ := (hcut false ⟨(x,d),hx⟩).mp he
    change d = 0 at hd
    change x 0 = 0 at ht
    subst d
    change (a.unfolding (c false)).index (x,0) = (a.unfolding (c true)).index (x,0)
    rw [a.index_time,a.index_time]
    change (((c false).point (x 0),a.cell _ _), (0 : Fin 3)) =
      (((c true).point (x 0),a.cell _ _), (0 : Fin 3))
    rw [ht]
    change (((Time.double L h b false).point 0,a.cell _ _), (0 : Fin 3)) =
      (((Time.double L h b true).point 0,a.cell _ _), (0 : Fin 3))
    rw [Time.double_zero,Time.double_zero]
  · intro e he
    obtain ⟨hed,het,heb,hei,hep⟩ := mem_panel.mp he
    obtain ⟨u,v,hu,hv,hcell⟩ := hcover e.1.2 hei hep
    let x := offset j 0 u v
    have hx : x ∈ box p.r := offset_mem j (within_zero p.r) hu hv
    obtain ⟨hx₁,hx₂⟩ := offset_bond hr hx 0
    refine ⟨⟨(x,0),hx₁⟩,?_,hx₂⟩
    change (a.unfolding (c false)).index (x,0) = e
    rw [a.index_time]
    change (((Time.double L h b false).point (x 0),a.cell (x j.succ) (x (other j).succ)), (0 : Fin 3)) = e
    have ht : e.1.1 = (b,-1) := Prod.ext heb (add_right_cancel (het.trans (neg_add_cancel 1).symm))
    dsimp only [x]
    rw [offset_time,offset_normal,offset_tangent,Time.double_zero,hcell]
    exact Prod.ext (Prod.ext ht.symm rfl) hed.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam
end
