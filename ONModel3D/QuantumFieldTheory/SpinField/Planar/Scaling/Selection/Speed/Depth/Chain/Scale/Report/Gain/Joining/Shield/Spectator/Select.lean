module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Sense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Density

/-! Choose the physical limiting function on each drawing, with measurable expectations against any countable list of continuous tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Filter MeasureTheory
open scoped Topology Classical
variable {X : Type} [MeasurableSpace X]

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)
open Zoom (views dense_clip cylinder_view)
variable {O : Set (Point 2)} {μ : FieldLaw 2}
    {ι : Type} [Countable ι] [Nonempty ι]

theorem select_views (f : ℕ → X → Sight O → ℝ) (P : X → (Field 2 → ℝ) → Prop)
    (hm : ∀ n Y, Measurable fun x => f n x Y)
    (hb : ∀ x Y, ∃ C, ∀ n, |f n x Y| ≤ C)
    (h : ∀ x (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
      ∃ v, P x v ∧ ∀ Y, Tendsto (fun n => f n x Y) (U : Filter ℕ)
        (𝓝 (∫ ω, Y.val ω * v ω ∂μ.toMeasure))) (Y : ι → Sight O) :
    ∃ v : X → Field 2 → ℝ, (∀ x, P x (v x)) ∧
      ∀ i, Measurable fun x => ∫ ω, (Y i).val ω * v x ω ∂μ.toMeasure := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  obtain ⟨a,ha⟩ := Refinement.diagonal (fun i n x => f n x (Y (e i)))
    (fun i n => hm n _) (fun x i => hb x _)
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  let U := fun x => V.map (fun n => a.seq n x)
  have hv : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu (x) : (U x : Filter ℕ) ≤ atTop :=
    (show Tendsto (fun n => a.seq n x) atTop atTop from
      tendsto_atTop_mono (fun n => a.above n x) tendsto_id).mono_left hv
  choose v hp ht using fun x => h x (U x) (hu x)
  refine ⟨v,hp,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := he i
  obtain ⟨g,hg,hl⟩ := ha j
  refine Eq.mp (congrArg Measurable (funext fun x => ?_)) hg
  have hh : Tendsto (fun n => f (a.seq n x) x (Y (e j))) (V : Filter ℕ)
      (𝓝 (∫ ω, (Y (e j)).val ω * v x ω ∂μ.toMeasure)) := (ht x _).comp tendsto_map
  exact tendsto_nhds_unique ((hl x).mono_left hv) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
