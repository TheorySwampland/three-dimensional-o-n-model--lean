module

public import ONModel3D.StatisticalMechanics.Cylinder.Damping.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Uniform
import Mathlib.Tactic

/-! Transfer of the truncation to the first column of a Haar frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping

open Direction MeasureTheory
open Character (haar)

variable {N : ℕ+} {c ε : ℝ}

theorem column_integral {S : Set (Spin N)} (hS : MeasurableSet S) (c : ℝ) (L : ℕ+) :
    (∫ g in column ⁻¹' S,
      Real.exp (-c * L.val * ‖(column g).val - (north N).val‖^2) ∂haar (GroupO N)) =
    ∫ x in S, Real.exp (-c * L.val * ‖x.val - (north N).val‖^2) ∂sphereLaw N := by
  have hu := Frame.uniform N
  have hc : Continuous fun x : Spin N =>
      Real.exp (-c * L.val * ‖x.val - (north N).val‖^2) :=
    (continuous_const.mul ((continuous_subtypeVal.sub continuous_const).norm.pow 2)).rexp
  have he := setIntegral_map (μ := haar (GroupO N)) hS hc.aestronglyMeasurable hu.measurable.aemeasurable
  rw [hu.map_eq] at he
  exact he.symm

theorem group_bound (N : ℕ+) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+,
      (Real.sqrt L.val)^(N.val-1) *
        (∫ g : GroupO N,
          Real.exp (-c * L.val * ‖(column g).val - (north N).val‖^2) ∂haar (GroupO N)) ≤ C := by
  obtain ⟨C,hC,h⟩ := bound N hc
  refine ⟨C,hC,fun L => ?_⟩
  have he := column_integral (N := N) MeasurableSet.univ c L
  rw [Set.preimage_univ,setIntegral_univ,setIntegral_univ] at he
  rw [he]
  exact h L

theorem group_tail (N : ℕ+) (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ+,
      (Real.sqrt L.val)^(N.val-1) *
        (∫ g in {g : GroupO N | A ≤ Real.sqrt L.val * ‖(column g).val - (north N).val‖},
          Real.exp (-c * L.val * ‖(column g).val - (north N).val‖^2) ∂haar (GroupO N)) ≤ ε := by
  obtain ⟨A,hA,h⟩ := tail N hc hε
  refine ⟨A,hA,fun L => ?_⟩
  have hs : MeasurableSet {x : Spin N | A ≤ radius (Real.sqrt L.val) x} :=
    measurableSet_le measurable_const (continuous_radius N _).measurable
  exact (congrArg ((Real.sqrt L.val)^(N.val-1) * ·) (column_integral hs c L)).le.trans (h L)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping
end
