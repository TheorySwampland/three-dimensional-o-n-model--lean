module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A projection on the cells of the two subdivisions is a height
table. Its height variables can also be used as public labels on the
fixed table at twice the precision bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics NonGaussian Critical
open scoped Classical
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Index Row Heights cell table read coefficient)
open Recovery.Letter.White (signal)
open Draw (Rebuild projection)
open Block (width)
local notation "Ω" => SpinConfiguration 2

variable {q r L : ℕ} {c : Site} {d K m δ : ℝ} {ν : Mesh.Grid.Law}

def Second.tile (c : Site) (L : ℕ) (hq : 0 < q) (hr : 0 < r) (hK : 1 ≤ K)
    (hd : ((q*r:ℕ):ℝ)⁻¹ ≤ d) : Second (Index q) (Row q r) q d K c L where
  zone i a := Recovery.Letter.Piece.room c L i a
  label _ a := a
  cell i a := Recovery.Letter.Piece.cell c L i a
  parent _ := Prod.fst
  factor _ _ := 1
  inside _ _ := Finset.Subset.refl _
  apart _ := room_apart
  full _ _ hx := room_full hq hx
  subset _ _ := Finset.filter_subset _ _
  disjoint i := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ hab
    rw [cell_pair a b,cell_pair a' b']
    exact room_apart (fun h => hab ((pairIndex q r).injective h))
  cover i h x hx := by
    obtain ⟨b,hb⟩ := Recovery.Letter.Piece.Inside.exists_next (Finset.mem_filter.mp hx).2 hr
    exact ⟨(h,b),Finset.mem_filter.mpr ⟨hx,hb⟩⟩
  small i := by
    rintro ⟨a,b⟩ x hx z hz
    rw [cell_pair a b] at hx hz
    exact (room_diameter (Nat.mul_pos hq hr) hx hz).trans
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  bound _ _ := ⟨le_rfl,hK⟩

theorem Second.tile_rows (ν : Mesh.Grid.Law) (c : Site) (L : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hK : 1 ≤ K) (hd : ((q*r:ℕ):ℝ)⁻¹ ≤ d) (hm : 0 < m) :
    (Second.tile c L hq hr hK hd).rows (boxSum ν (width L)) m = projection ν c L q r m := by
  funext i σ e k
  have hp : 0 ≤ m * (1 + (e k.1.1 : ℝ)) :=
    mul_nonneg hm.le (add_nonneg zero_le_one (e k.1.1).property.1)
  simp only [Second.rows,Second.tile,signal,one_mul,projection,Recovery.Letter.Piece.table,
    Recovery.Letter.Piece.read,Signal.field,Recovery.Letter.Piece.coefficient,Real.sqrt_div hp,← Finset.mul_sum]
  ring

theorem height_projection {A : Type} [Fintype A] [MeasurableSpace A] {P : Sensor A c L}
    (hq : 0 < q) (hr : 0 < r) (hK : 1 ≤ K) (hd : ((q*r:ℕ):ℝ)⁻¹ ≤ d) (hm : 0 < m)
    (D : Rebuild P volume (projection ν c L q r m) δ) :
    HeightTable ν (Index q) q d K m δ P := by
  refine ⟨Heights q,Row q r,inferInstance,inferInstance,volume,inferInstance,
    Second.tile c L hq hr hK hd,id,MeasurePreserving.id _,?_⟩
  rw [Second.tile_rows ν c L hq hr hK hd hm]
  exact ⟨D⟩

variable {E H J : Type} [MeasurableSpace E]

def Second.fixed (Y : Second H J q d K c L) {K' : ℝ} (hb : 2*K ≤ K') (hm : 0 < m)
    {g : E → H → unitInterval} (hg : Measurable g) : First E J q d K' m c L where
  cell := Y.cell
  label i j := Y.label i (Y.parent i j)
  weight i e j := Y.factor i j * (m * (1 + (g e (Y.parent i j) : ℝ)))
  inside i j := (Y.subset i j).trans (Y.inside i _)
  apart := Y.disjoint
  small := Y.small
  positive i e j := mul_pos (zero_lt_one.trans_le (Y.bound i j).1)
    (mul_pos hm (add_pos_of_pos_of_nonneg one_pos (g e (Y.parent i j)).property.1))
  bound i e j := by
    have h := (g e (Y.parent i j)).property
    refine (mul_le_mul (Y.bound i j).2 (mul_le_mul_of_nonneg_left
      (show 1 + (g e (Y.parent i j) : ℝ) ≤ 2 by linarith only [h.2]) hm.le)
      (mul_nonneg hm.le (add_nonneg zero_le_one h.1))
      (zero_le_one.trans ((Y.bound i j).1.trans (Y.bound i j).2))).trans ?_
    rw [show K * (m*2) = 2*K*m by ring]
    exact mul_le_mul_of_nonneg_right hb hm.le
  measurable i j := (((measurable_subtypeVal.comp
    ((measurable_pi_apply (Y.parent i j)).comp hg)).const_add 1).const_mul m).const_mul _

theorem HeightTable.fixed {A : Type} [Fintype A] [MeasurableSpace A] [Fintype H]
    {P : Sensor A c L} {K' : ℝ} (h : HeightTable ν H q d K m δ P) (hb : 2*K ≤ K')
    (hm : 0 < m) : FixedTable ν q d K' m δ P := by
  obtain ⟨E,I,hE,hI,π,hπ,Y,g,hg,⟨D⟩⟩ := h
  exact ⟨E,I,hE,hI,π,hπ,Y.fixed hb hm hg.measurable,⟨D⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
