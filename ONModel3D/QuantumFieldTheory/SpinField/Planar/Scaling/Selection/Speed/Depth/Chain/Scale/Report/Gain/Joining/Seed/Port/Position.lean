module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Project

/-! Restrict a complete raw pattern to a translated window and
extend it measurably by a fixed exterior. The record on this
window is therefore a split projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

variable {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W]
    {Λ Γ T : Finset Site} {R L : ℕ} {w : Weight Λ W}
    {P : Sensor A 0 L} {D H : Evidence W} {E : Evidence (Word A R)}

variable {v : Site} {π : W → Word A R}

def Fits (Γ Λ : Finset Site) (v : Site) : Prop :=
  ∀ i ∈ Γ, v+i ∈ Λ

namespace Fits

variable (h : Fits Γ Λ v)

def embed (i : ↥Γ) : ↥Λ := ⟨v+i.val,h _ i.property⟩

def pull (x : Pattern 2 Λ) : Pattern 2 Γ := x ∘ h.embed

def push (v : Site) (x : Pattern 2 Γ) : Pattern 2 Λ :=
  fun j => if hj : j.val-v ∈ Γ then x ⟨_,hj⟩ else Stress.Fixed.exterior 0 j.val

theorem measurable_pull : Measurable h.pull := by
  exact Measurable.of_eval fun i => measurable_pi_apply (h.embed i)

theorem measurable_push (v : Site) :
    Measurable (push (Γ := Γ) (Λ := Λ) v) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.val-v ∈ Γ
  · simp only [push,dite_eq_left hj]
    exact measurable_pi_apply _
  simp only [push,dite_eq_right hj]
  exact measurable_const

theorem recover (x : Pattern 2 Γ) : h.pull (push v x) = x := by
  funext i
  have he : (h.embed i).val - v = i.val := add_sub_cancel_left _ _
  rw [pull,Function.comp_apply,push,dite_eq_left (show (h.embed i).val-v ∈ Γ from he.symm ▸ i.property)]
  exact congrArg x (Subtype.ext he)

def project (hs : Function.Surjective π) : Project Λ W A R Γ where
  view := Prod.map h.pull π
  lift := Prod.map (push v) (Function.surjInv hs)
  right _ := Prod.ext (h.recover _) (Function.surjInv_eq hs _)
  measurable := (h.measurable_pull.comp measurable_fst).prodMk
    ((measurable_of_finite π).comp measurable_snd)
  section_map := ((measurable_push v).comp measurable_fst).prodMk
    ((measurable_of_finite (Function.surjInv hs)).comp measurable_snd)

end Fits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
