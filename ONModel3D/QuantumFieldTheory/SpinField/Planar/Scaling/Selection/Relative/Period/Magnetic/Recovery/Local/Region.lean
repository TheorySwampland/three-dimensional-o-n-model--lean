module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exterior of the occupied open cubes splits into the
half-open lattice cells. In an occupied cell only the strip
outside its inner cube contributes to the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {v : ℝ} {i j : Site} {D : Finset Site} {x : Point 2}

def cube (v : ℝ) := Metric.ball (0 : Point 2) v

def outside (v : ℝ) (D : Finset Site) :=
  (⋃ i ∈ D, Metric.ball (embed i) v)ᶜ

def strip (v : ℝ) (D : Finset Site) (i : Site) :=
  if i ∈ D then shiftedCell (embed i) \ Metric.ball (embed i) v else shiftedCell (embed i)

theorem mem_cube : x ∈ cube v ↔ ‖x‖ < v := by rw [cube,Metric.mem_ball,dist_zero_right]

theorem mem_outside : x ∈ outside v D ↔ ∀ i ∈ D, v ≤ ‖x-embed i‖ := by
  simp [outside,Metric.mem_ball,dist_eq_norm]

theorem measurable_outside (v : ℝ) (D : Finset Site) : MeasurableSet (outside v D) :=
  (MeasurableSet.biUnion D.countable_toSet (fun _ _ => measurableSet_ball)).compl

theorem cell_iff : x ∈ shiftedCell (embed i) ↔ nearest x = i := by
  change x-embed i ∈ cell ↔ _
  rw [← nearest_zero_iff,sub_eq_add_neg,← map_neg,nearest_add,← sub_eq_add_neg,sub_eq_zero]

theorem in_cell (hv : v ≤ 1/2) (hx : x ∈ Metric.ball (embed i) v) :
    x ∈ shiftedCell (embed i) := by
  rw [Metric.mem_ball,dist_eq_norm] at hx
  apply mem_cell.mpr
  intro j
  have h := (norm_le_pi_norm (x-embed i) j).trans_lt (hx.trans_le hv)
  rw [Real.norm_eq_abs] at h
  exact ⟨by linarith only [(abs_lt.mp h).1],(abs_lt.mp h).2⟩

theorem mem_strip (hv : v ≤ 1/2) :
    x ∈ strip v D i ↔ nearest x = i ∧ x ∈ outside v D := by
  have hh : x ∈ strip v D i ↔ nearest x = i ∧ (i ∈ D → x ∉ Metric.ball (embed i) v) := by
    by_cases hi : i ∈ D <;> simp only [strip,hi,ite_true,ite_false,mem_sdiff,cell_iff] <;> tauto
  rw [hh]
  refine and_congr_right fun he => ⟨?_,?_⟩
  · intro hi hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    have hji := (cell_iff.mp (in_cell hv hx)).symm.trans he
    exact hi (hji ▸ hj) (hji ▸ hx)
  exact fun hx hi h => hx (mem_iUnion₂.mpr ⟨i,hi,h⟩)

theorem strip_measurable (v : ℝ) (D : Finset Site) (i : Site) :
    MeasurableSet (strip v D i) := by
  unfold strip
  split
  · exact (measurableSet_shiftedCell _).diff measurableSet_ball
  exact measurableSet_shiftedCell _

theorem union_strip (hv : v ≤ 1/2) (D : Finset Site) : (⋃ i, strip v D i) = outside v D := by
  ext x
  simp only [mem_iUnion,mem_strip hv]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem strip_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Point 2 → E} (hv : v ≤ 1/2) (hf : IntegrableOn f (outside v D)) :
    HasSum (fun i => ∫ x in strip v D i, f x) (∫ x in outside v D, f x) := by
  have hd : Pairwise (fun i j => Disjoint (strip v D i) (strip v D j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (((mem_strip hv).mp hi).1.symm.trans ((mem_strip hv).mp hj).1)
  rw [← union_strip hv] at hf ⊢
  exact hasSum_integral_iUnion (strip_measurable v D) hd hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
