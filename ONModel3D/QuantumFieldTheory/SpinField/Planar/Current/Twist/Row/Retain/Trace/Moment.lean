module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Collide

/-! Dyadic cells of a finite graph are read through its local chart.
A collision can meet at most 27 adjacent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Adaptive Relative
open Bridge.Marked (stay)
open Long.Cone.Calm (tile_index_eq)
open scoped ENNReal
open Long.Cone.Order

def cell (S : Arrival) (o : Site) (i : ℕ) (g : Site) : Finset S.I :=
  Finset.univ.filter fun x => S.loc x ∈ tile o i g

theorem mem_cell {S : Arrival} {o : Site} {i : ℕ} {g : Site} {x : S.I} :
    x ∈ cell S o i g ↔ S.loc x ∈ tile o i g := by simp [cell]

def cellMax (S : Arrival) (o : Site) (i n : ℕ) : Reading S.I :=
  fun s => (tiles n).sup fun g => ENNReal.ofReal (stay (cell S o i g) s)

theorem measurable_cellMax (S : Arrival) (o : Site) (i n : ℕ) :
    Measurable (cellMax S o i n) := by
  have he : cellMax S o i n =
      (tiles n).sup fun g => fun s => ENNReal.ofReal (stay (cell S o i g) s) := by
    funext s
    rw [Finset.sup_apply]
    rfl
  rw [he]
  refine Finset.sup_induction (p := Measurable) measurable_const (fun f hf h hh => hf.sup hh)
    fun g _ => ?_
  unfold stay
  fun_prop

theorem cells_sum (S : Arrival) (o : Site) (i n : ℕ) (F : S.I → ℝ) (hF : 0 ≤ F) :
    ∑ g ∈ tiles n, ∑ x ∈ cell S o i g, F x ≤
      ∑ x ∈ Finset.univ.filter (fun x => S.loc x ∈ block o (i+n)), F x := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hF _
    intro x hx
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tile_sub hg (mem_cell.mp hx)⟩
  intro g _ g' _ hgg'
  refine Finset.disjoint_left.mpr fun x hx hx' => hgg' ?_
  rw [← tile_index_eq (mem_cell.mp hx),← tile_index_eq (mem_cell.mp hx')]

theorem near_sum (S : Arrival) (F : S.I → ℝ≥0∞) (o : Site) (i n : ℕ) (x : Site)
    {A : Finset S.I} (hA : ∀ y ∈ A, (S.loc y) ∈ block o (i+n) ∧ ∀ k, |(S.loc y) k - x k| ≤ 2^i) :
    ∑ y ∈ A, F y ≤ ∑ g ∈ nearTiles o i x ∩ tiles n, ∑ y ∈ cell S o i g, F y := by
  classical
  have h₁ : ∑ y ∈ A, F y ≤ ∑ y ∈ A, ∑ g ∈ nearTiles o i x ∩ tiles n,
      if y ∈ cell S o i g then F y else 0 := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨ha,hb⟩ := hA y hy
    have hm : tileIndex o i (S.loc y) ∈ nearTiles o i x ∩ tiles n :=
      Finset.mem_inter.mpr ⟨index_near hb,index_mem ha⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun g =>
      if y ∈ cell S o i g then F y else 0) (fun _ _ => zero_le) hm)
    rw [ite_eq_left (mem_cell.mpr (mem_tile_index o i (S.loc y)))]
  refine h₁.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.mp hy).2)
    fun _ _ _ => zero_le

open scoped Classical
open Dipole.Label (Far)
open Long.Cone.Calm (coord_close)

theorem close_le {S : Arrival} {s : S.I → ℝ} (hs : s ≤ 1) {o : Site} {i n R : ℕ} (hR : R ≤ 2^i)
    {P : Finset S.I} (hP : ∀ y ∈ P, (S.loc y) ∈ block o (i+n)) (x : Site) :
    ∑ y ∈ P.filter (fun y => ¬ Far R x (S.loc y)), ENNReal.ofReal (1 - s y) ≤
      27 * cellMax S o i n s := by
  refine (near_sum S (fun y => ENNReal.ofReal (1 - s y)) o i n x fun y hy => ⟨hP y
    (Finset.mem_filter.mp hy).1,fun k => (coord_close (Finset.mem_filter.mp hy).2 k).trans
      (by exact_mod_cast hR)⟩).trans ?_
  have he (g : Fin 3 → ℤ) : ∑ y ∈ cell S o i g, ENNReal.ofReal (1 - s y) =
      ENNReal.ofReal (stay (cell S o i g) s) := by
    rw [stay,ENNReal.ofReal_sum_of_nonneg fun y _ => by have h1 : s y ≤ 1 := hs y; linarith]
  simp only [he]
  exact near_sup _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
