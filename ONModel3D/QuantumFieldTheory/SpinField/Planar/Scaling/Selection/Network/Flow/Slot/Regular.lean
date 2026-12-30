module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Display

/-! The analytic hypotheses on an observed local loop follow from the one matrix inverse at the base table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

namespace Room

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

variable {x : (ι → ℝ) → Table.Map F.Tone} {I : (ι → ℝ) → Mass F u} {O : (ι → ℝ) → Mass F u →L[ℝ] ℝ}
    (hu : IsUnit (denominator F γ (ladders o η (F.slice o η.width))))
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hi : AnalyticAt ℝ I 0) (ho : AnalyticAt ℝ O 0)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem atom_analytic (hi : AnalyticAt ℝ I 0) :
    AnalyticAt ℝ (fun z => Line.atom (I z)) 0 :=
  ((Line.atom (E := W)).analyticAt _).comp hi

include hu hx hx₀ hi ho in
theorem regular : (h.display p o x I O).Regular := by
  have hl := (ladders_analytic o η).comp_of_eq hx hx₀
  have hy := (outer_analytic h.fit.one h.upper η o (x 0)).comp hx
  have hy' := ((Line.move (E := W) (F := V) 0).analyticAt _).comp hy
  have ho' := ((Line.move (E := W) (F := ℝ) 0).analyticAt _).comp ho
  have hi' := atom_analytic hi
  refine ⟨?_,?_,fun j => ?_,?_,?_,?_,fun j => ?_,?_,
    Eventually.of_forall (h.display_past p o x I O),
    Eventually.of_forall (h.display_send p o x I O)⟩
  · exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ListTable κ) (F := Block κ)
      (atLevel 0) _).comp hl
  · exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ListTable κ) (F := Transfer κ)
      (∑' n, term F γ n) _).comp hl
  · have hd : AnalyticAt ℝ (fun _ : Z => discount F γ j) 0 := analyticAt_const
    exact hd.smul ((ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ListTable κ)
      (F := Block κ) (atLevel (j+1)) _).comp hl)
  · exact analytic_apply hy' ((h.positive.analyticAt _).comp hi')
  · exact analytic_apply ho' (((1 + h.positive).analyticAt _).comp hi')
  · exact analytic_comp ho' analyticAt_const
  · exact analytic_comp ho analyticAt_const
  · rw [display_operator,hx₀]
    exact hu

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
