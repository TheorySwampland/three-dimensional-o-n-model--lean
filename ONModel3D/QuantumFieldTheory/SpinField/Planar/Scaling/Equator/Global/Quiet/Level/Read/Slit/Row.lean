module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A simultaneous product bound for all cells of one colour.
Only the cells of the selected colour need large disjoint cubes.
Their widths can vary from one cell to the next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit

open Finset MeasureTheory StatisticalMechanics
open Wall Wall.Colour
open Plane (sample)
open Prior.Sheet Prior.Volume

variable {I : Type} [Fintype I] {m n : ℕ} {J P : Finset Site}
    {t : I → Tile m} {p : I → ℕ} {Q A D : ℝ}

/-- The deletion comparison applies to the local exponential test. -/
theorem local_meter (hf : Fixed Q A) (ha : 0 < A) (t : Tile m) (hs : Sparse J Q) :
    Local (8*t.width) (fun x => meter (t.score J x/A)) 10 := by
  have hw := t.pos
  have hz (r : ℕ) : move 0 (box r) = box r := by
    ext x
    simpa using (mem_move (Λ := box r) 0 x)
  have hi : box (8*t.width) ⊆ box t.scaled := Critical.Cut.box_subset (by unfold Tile.scaled; omega)
  have hj : t.base J ⊆ box t.scaled :=
    (t.offset_mono inter_subset_right).trans (t.offset_small.trans hi)
  have ht : move 0 (box (4*t.width)) ⊆ box t.scaled := by
    rw [hz]
    exact Critical.Cut.box_subset (by unfold Tile.scaled; omega)
  have hu : t.offset t.part ⊆ move 0 (box t.width) := by
    rw [hz]
    exact t.offset_le t.fits
  have hp : Sparse (t.base J) Q := (hs.restrict inter_subset_left).translate _
  have hd : Disjoint (t.offset t.edge) (move 0 (box (2*t.width))) := by
    rw [hz]
    exact t.offset_edge
  have he := (t.offset_mono t.edge_small).trans (t.offset_small.trans hi)
  refine ⟨by omega,meter_continuous.comp (continuous_gain.div_const _),
    fun _ => (meter_pos _).le,?_,hf hw ht hp hj hu he hd⟩
  intro x y h
  have eq (z) : meter (t.score J z/A) = meter (t.charge J z/A) := by
    rw [Tile.charge,← max_div_div_right ha.le,zero_div,meter,meter,max_eq_left
      (le_max_right _ _)]
  change meter (t.score J x/A) = meter (t.score J y/A)
  rw [eq x,eq y,t.charge_local J h]

def Separated (t : I → Tile m) (p : I → ℕ) : Prop :=
  ∀ i j, i ≠ j → p i = p j → Disjoint (t i).big (t j).big

theorem row_bound (hd : Separated t p) (hp : Price D)
    (hs : Sparse (J ∪ pieces t univ) Q) (hf : Fixed Q A) (ha : 0 < A) (j : ℕ) :
    Moment (sample m).toMeasure (fun x => ∑ i ∈ row p j, cost J t p i x)
      A ((1+D*10)^Fintype.card I) := by
  have he (x : Config) : (∑ i ∈ row p j, cost J t p i x) =
      ∑ i : ↥(row p j), cost J t p i.val x := (sum_coe_sort ..).symm
  simp_rw [he]
  let F := fun i : ↥(row p j) => fun x =>
    meter ((t i.val).score (record J t p (p i.val)) x/A)
  have hF (i : ↥(row p j)) : Local (8*(t i.val).width) (F i) 10 :=
    local_meter hf ha _ (pins hs _)
  have hsep : Pairwise fun i l : ↥(row p j) => Disjoint (t i.val).big (t l.val).big := by
    intro i l hil
    exact hd _ _ (fun e => hil (Subtype.ext e))
      ((mem_filter.mp i.property).2.trans (mem_filter.mp l.property).2.symm)
  have hb := hp.product hF (fun i => (t i.val).inside) hsep
  have hv : Fintype.card ↥(row p j) ≤ Fintype.card I := by
    rw [Fintype.card_coe]
    exact card_le_univ _
  have hD := hp.pos
  refine Moment.of_product ha (fun i => continuous_gain.comp (continuous_shift _)) (hb.trans ?_)
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit
end
