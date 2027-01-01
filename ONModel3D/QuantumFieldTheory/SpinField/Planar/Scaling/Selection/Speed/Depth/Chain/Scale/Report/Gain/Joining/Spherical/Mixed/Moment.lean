module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change

/-! Read an arbitrary fixed program on moving chart legs. Even
collisions respect the exact zero convention in the physical law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open QFTInfra.Foundation (radius)
open MeasureTheory

namespace Borel

variable {K : Kernel 2} {δ : ℝ} {X : Type} [MeasurableSpace X]
    {κ : Type} [Fintype κ] {s : Diagram.Shape}

theorem kernel (h : (magneticExtension K).IsConformal (fun _ => δ)) (n : ℕ) :
    Measurable (fun q : (Fin n → Fin 2) × (Fin n → Point 2) =>
      if Function.Injective q.2 then K n q.1 q.2 else 0) := by
  refine measurable_from_prod_countable_right fun l => ?_
  have hc := (h.smooth n (.inl ∘ l)).continuousOn
  rw [magneticExtension_spin] at hc
  let S := {x : Fin n → Point 2 | Function.Injective x}
  have hm : MeasurableSet S := (Stress.Fixed.Construction.isOpen_injective_config n).measurableSet
  exact ContinuousOn.measurable_piecewise (s := S) (f := K n l)
    hc (continuous_const (y := (0:ℝ))).continuousOn hm

theorem moment (h : (magneticExtension K).IsConformal (fun _ => δ))
    {α : Type} {y : X → α → Leg} (hy : ∀ i, Measurable (fun x => y x i)) (t : Multiset α) :
    Measurable (fun x => Grade.law K δ (t.map (token ℝ ∘ y x)).prod) := by
  simp_rw [← Source.list_word]
  change Measurable (fun x => Mark.moment (Grade.law K δ) (Source.list (y x) t))
  let m := t.toList.length
  let z := fun x => fun i : Fin m => y x (t.toList.get i)
  let p := fun x => fun i : Fin m => (z x i).1
  let l := fun x => fun i : Fin m => (z x i).2.2
  let a := fun x => ∏ i : Fin m, (z x i).2.1.val ^ δ
  have ha : Measurable a := Finset.measurable_fun_prod _
    fun i _ => (measurable_subtypeVal.comp (hy (t.toList.get i)).snd.fst).pow_const δ
  have hp : Measurable p :=
    measurable_pi_iff.mpr fun i => (hy (t.toList.get i)).fst
  have hl : Measurable l :=
    measurable_pi_iff.mpr fun i => (hy (t.toList.get i)).snd.snd
  convert (ha.mul ((kernel h m).comp (hl.prodMk hp))) using 1
  symm
  funext x
  rw [Grade.law_entry h]
  change a x * (if Function.Injective (p x) then K m (l x) (p x) else 0) = _
  rw [mul_ite,mul_zero]
  rfl

theorem finish (h : (magneticExtension K).IsConformal (fun _ => δ))
    {α β : Type} {y : X → α → Leg} (hy : ∀ i, Measurable (fun x => y x i))
    (d : β → ℝ) (P : Cut.Program α β) :
    Measurable (fun x =>
      Grade.law K δ (Source.value (Grade.law K δ) (token ℝ ∘ y x) d P)) := by
  have hm (v : Cut.Slot α β) :
      Measurable (fun x => Cut.Free.slot (Grade.law K δ) (y x) d v) := by
    cases v with
    | inl t => exact moment h hy t
    | inr _ => exact measurable_const
  simp_rw [Source.finish,Source.slot_token,Cut.Program.finish_eq_sum]
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (Finset.measurable_fun_prod _ fun _ _ => hm _)

end Borel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
