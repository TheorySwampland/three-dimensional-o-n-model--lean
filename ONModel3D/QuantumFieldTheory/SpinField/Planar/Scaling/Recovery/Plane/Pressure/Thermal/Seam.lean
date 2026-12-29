module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover.Basic
public import Mathlib.Data.ZMod.Basic

/-! The spatial and temporal cuts are partitioned into the pieces of
their rectangular covers. A piece of radius zero has at most one edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam

open Finset

variable {I : Type} [Fintype I]

abbrev SpatialEdge (D : Shape I) (L : ℕ+) := (ZMod L.val × Cell D) × Fin 3
abbrev TemporalEdge (D : Shape I) (L : ℕ+) := ((Bool × ZMod L.val) × Cell D) × Fin 3

/-- All positive spatial edges crossing a glued face. -/
def vertical (D : Shape I) (L : ℕ+) : Finset (SpatialEdge D L) := by
  classical
  exact univ.filter fun e => ∃ j : Fin 2, e.2 = j.succ ∧ (D e.1.2.tile j).val ≤ e.1.2.coord j+1

theorem mem_vertical {D : Shape I} {L : ℕ+} {e : SpatialEdge D L} :
    e ∈ vertical D L ↔ ∃ j : Fin 2, e.2 = j.succ ∧ (D e.1.2.tile j).val ≤ e.1.2.coord j+1 := by
  classical
  simp only [vertical,mem_filter,mem_univ,true_and]

/-- The portion of one glued face covered by a piece in its two
tangential coordinates. -/
def face (D : Shape I) (L : ℕ+) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) : Finset (SpatialEdge D L) := by
  classical
  exact (vertical D L).filter fun e => e.2 = j.succ ∧ e.1.2.tile = i ∧
    p.Covers ((e.1.2.coord (other j)).toNat,e.1.1.val)

theorem mem_face {D : Shape I} {L : ℕ+} {i : I} {j : Fin 2}
    {p : Piece (D i (other j)).val L.val} {e : SpatialEdge D L} :
    e ∈ face D L i j p ↔ e.2 = j.succ ∧ e.1.2.tile = i ∧
      (D e.1.2.tile j).val ≤ e.1.2.coord j+1 ∧
      p.Covers ((e.1.2.coord (other j)).toNat,e.1.1.val) := by
  classical
  simp only [face,mem_filter,mem_vertical]
  constructor
  · rintro ⟨⟨k,hk,hb⟩,hj,hi,hp⟩
    have he : k = j := Fin.succ_inj.mp (hk.symm.trans hj)
    subst k
    exact ⟨hj,hi,hb,hp⟩
  · rintro ⟨hj,hi,hb,hp⟩
    exact ⟨⟨j,hj,hb⟩,hj,hi,hp⟩

/-- The temporal edges that switch sheets in the twisted clock. -/
def temporal (D : Shape I) (L : ℕ+) : Finset (TemporalEdge D L) := by
  classical
  exact univ.filter fun e => e.2 = 0 ∧ e.1.1.2+1 = 0

theorem mem_temporal {D : Shape I} {L : ℕ+} {e : TemporalEdge D L} :
    e ∈ temporal D L ↔ e.2 = 0 ∧ e.1.1.2+1 = 0 := by
  classical
  simp only [temporal,mem_filter,mem_univ,true_and]

/-- The part of the temporal cut on one sheet and in one cell tile
covered by the specified spatial piece. -/
def panel (D : Shape I) (L : ℕ+) (b : Bool) (i : I)
    (p : Piece (D i 0).val (D i 1).val) : Finset (TemporalEdge D L) := by
  classical
  exact (temporal D L).filter fun e => e.1.1.1 = b ∧ e.1.2.tile = i ∧
    p.Covers ((e.1.2.coord 0).toNat,(e.1.2.coord 1).toNat)

theorem mem_panel {D : Shape I} {L : ℕ+} {b : Bool} {i : I}
    {p : Piece (D i 0).val (D i 1).val} {e : TemporalEdge D L} :
    e ∈ panel D L b i p ↔ e.2 = 0 ∧ e.1.1.2+1 = 0 ∧ e.1.1.1 = b ∧ e.1.2.tile = i ∧
      p.Covers ((e.1.2.coord 0).toNat,(e.1.2.coord 1).toNat) := by
  classical
  simp only [panel,mem_filter,mem_temporal,and_assoc]

omit [Fintype I] in
private theorem covers_zero {W H : ℕ} {p : Piece W H} {z : ℕ × ℕ}
    (hr : p.r = 0) (h : p.Covers z) : z = (p.x,p.y) := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact Prod.ext (by omega) (by omega)

theorem face_card_zero {D : Shape I} {L : ℕ+} {i : I} {j : Fin 2}
    {p : Piece (D i (other j)).val L.val} (hr : p.r = 0) :
    (face D L i j p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨haJ,haI,haEnd,haP⟩ := mem_face.mp ha
  obtain ⟨hbJ,hbI,hbEnd,hbP⟩ := mem_face.mp hb
  have he := (covers_zero hr haP).trans (covers_zero hr hbP).symm
  refine Prod.ext (Prod.ext (ZMod.val_injective _ (congrArg Prod.snd he)) ?_) (haJ.trans hbJ.symm)
  refine Cell.ext_axis j (haI.trans hbI.symm) ?_ ?_
  · have haV := (a.1.2.valid j).2
    have hbV := (b.1.2.valid j).2
    rw [haI] at haEnd haV
    rw [hbI] at hbEnd hbV
    omega
  · have h := congrArg Prod.fst he
    have haV := (a.1.2.valid (other j)).1
    have hbV := (b.1.2.valid (other j)).1
    omega

theorem panel_card_zero {D : Shape I} {L : ℕ+} {b : Bool} {i : I}
    {p : Piece (D i 0).val (D i 1).val} (hr : p.r = 0) :
    (panel D L b i p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨haJ,haEnd,haB,haI,haP⟩ := mem_panel.mp ha
  obtain ⟨hcJ,hcEnd,hcB,hcI,hcP⟩ := mem_panel.mp hc
  have he := (covers_zero hr haP).trans (covers_zero hr hcP).symm
  have htime : a.1.1.2 = c.1.1.2 := add_right_cancel (haEnd.trans hcEnd.symm)
  refine Prod.ext (Prod.ext (Prod.ext (haB.trans hcB.symm) htime) ?_) (haJ.trans hcJ.symm)
  refine Cell.ext_axis 0 (haI.trans hcI.symm) ?_ ?_
  · have h := congrArg Prod.fst he
    have haV := (a.1.2.valid 0).1
    have hcV := (c.1.2.valid 0).1
    omega
  · change a.1.2.coord 1 = c.1.2.coord 1
    have h := congrArg Prod.snd he
    have haV := (a.1.2.valid 1).1
    have hcV := (c.1.2.valid 1).1
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam
end
