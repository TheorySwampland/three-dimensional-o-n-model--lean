module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Discount

/-! Retaining the exterior family preserves measurability of the marginal covered area, the extent, and the full spherical price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

namespace Background

open Spherical.Atlas
open Network.Volume (unitVolume)
open Set
variable {ι α β χ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype χ]
    {p : ι → Atlas.Space} {a : ι → ℝ}
    {q : α → Atlas.Space} {b : α → ℝ}
    {x : β → Atlas.Space} {c : β → ℝ}
    {v : χ → Atlas.Space} {d : χ → ℝ}
    {D s r : ℝ}

variable {κ : Type} {F : Frame κ} (M : Model F)
    (q : α → Atlas.Space) (b : α → ℝ) (D : ℝ) (a₀ : Wide)
    (g : Graph) (hb : ∀ i, 0 < b i)

theorem measurable_extra : Measurable (fun g : Graph => extra g.point g.initialScale q b D) := by
  refine Graph.measurable fun n => ?_
  let z : Graph.Input n → (Fin n ⊕ α) → Atlas.Space :=
    fun x => Sum.elim (Graph.assemble n x).point q
  let a : Graph.Input n → (Fin n ⊕ α) → ℝ :=
    fun x => Sum.elim (Graph.assemble n x).initialScale b
  have hz : Measurable z := by
    refine measurable_pi_iff.mpr ?_
    rintro (i|i)
    · exact Graph.measurable_point i
    exact measurable_const
  have ha : Measurable a := by
    refine measurable_pi_iff.mpr ?_
    rintro (i|i)
    · exact Graph.measurable_initial i
    exact measurable_const
  exact (Gap.measurable_total hz ha measurable_const).sub measurable_const

theorem measurable_extent : Measurable (fun g : Graph => extent q b D g F) := by
  have hm : Measurable (fun g : Graph => count g.word.2) :=
    (show Measurable (fun w : Flow.Family => count w.2) from
      measurable_family fun _ => measurable_count).comp Graph.measurable_word
  have hn := measurable_length.comp Graph.measurable_word
  exact ((measurable_const.add ((measurable_from_nat (f := fun m => (m:ℝ))).comp hn)).add
    ((measurable_from_nat (f := fun m => (m:ℝ))).comp hm)).add
      ((measurable_extra q b D).const_mul _)

theorem measurable_price : Measurable (fun g : Graph => price M q b D a₀ g) := by
  have hm : Measurable (fun g : Graph => count g.word.2) :=
    (show Measurable (fun w : Flow.Family => count w.2) from
      measurable_family fun _ => measurable_count).comp Graph.measurable_word
  have hn := measurable_length.comp Graph.measurable_word
  exact (((measurable_from_nat (f := fun m => M.cost^m)).comp hn).mul
    ((measurable_from_nat (f := fun m => M.mark^m)).comp hm)).mul
      (((measurable_extent q b D).const_mul _).exp)

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
