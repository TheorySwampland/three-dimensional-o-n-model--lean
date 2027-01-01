module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Band
import Mathlib.Tactic.Ring

/-! Compare two observations using the same complete chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}

def read (D : Finset Site) {U : Finset Site} (x : ↥U → A) :=
  Meet.Reading.project (sdiff_subset : U \ D ⊆ U) x

omit [Fintype A] in
theorem view (hU : U ⊆ box N) (h : box n ⊆ U) (D : Finset Site) :
    Sees (chart (mask D)) (read D ∘ (Meet.Reading.project hU : Word A N → _)) ∧
    Sees (read D ∘ (Meet.Reading.project hU : Word A N → _))
      (localChart (mask D) (h.trans hU)) := by
  constructor
  · intro x y he
    funext i
    obtain ⟨hi,ho⟩ := mem_sdiff.mp i.property
    have ht : mask D i.val (x ⟨i.val,hU hi⟩) = mask D i.val (y ⟨i.val,hU hi⟩) :=
      congrFun he ⟨i.val,hU hi⟩
    change x ⟨i.val,hU hi⟩ = y ⟨i.val,hU hi⟩
    simpa only [mask,ite_eq_right ho,Option.some.injEq] using ht
  intro x y e
  funext i
  change mask D i.val (x ⟨i.val,hU (h i.property)⟩) = mask D i.val (y ⟨i.val,hU (h i.property)⟩)
  by_cases hi : i.val ∈ D
  · simp [mask,hi]
  exact congrArg (mask D i.val) (congrFun e ⟨i.val,mem_sdiff.mpr ⟨h i.property,hi⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
