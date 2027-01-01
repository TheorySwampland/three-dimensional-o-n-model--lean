module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Position

/-! Pull each standing observation back by the same raw placement.
A pin outside the projected window reads nothing. -/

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

def stand (Γ : Finset Site) (v : Site) (π : W → Word A R) (E : Evidence (Word A R)) :
    Evidence W where
  pins := (Γ ∩ E.pins).image (v + ·)
  code x y := E.code (π x) (π y)
  equiv := ⟨fun _ => E.equiv.refl _,fun h => E.equiv.symm h,fun h g => E.equiv.trans h g⟩

theorem Fits.matching (h : Fits Γ Λ v) (hs : Function.Surjective π) (E : Evidence (Word A R)) :
    (h.project hs).Match (stand Γ v π E) E := by
  intro x y
  constructor
  · intro he
    exact ⟨fun i hi => he.1 (h.embed i)
      (mem_image.mpr ⟨i.val,mem_inter.mpr ⟨i.property,hi⟩,rfl⟩),he.2⟩
  intro he
  refine ⟨fun j hj => ?_,he.2⟩
  obtain ⟨i,hi,hij⟩ := mem_image.mp hj
  obtain ⟨hi,he'⟩ := mem_inter.mp hi
  have hj' : h.embed ⟨i,hi⟩ = j := Subtype.ext hij
  rw [← hj']
  exact he.1 ⟨i,hi⟩ he'

omit [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W] in
theorem pin {i : Site} :
    i ∈ (stand Γ v π E).pins ↔ i-v ∈ Γ ∧ i-v ∈ E.pins := by
  change i ∈ (Γ ∩ E.pins).image (v + ·) ↔ _
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [add_sub_cancel_left]
    exact mem_inter.mp hj
  exact fun hi => mem_image.mpr ⟨_,mem_inter.mpr hi,add_sub_cancel _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
