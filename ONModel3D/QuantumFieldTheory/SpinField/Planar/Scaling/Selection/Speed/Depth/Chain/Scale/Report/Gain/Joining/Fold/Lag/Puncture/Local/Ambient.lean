module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Channel
import Mathlib.Tactic.Ring

/-! A centered insertion can be measured on any larger cylinder. Both vacuum terms use the same signed total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Fold.Density (hole)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {w : List Signal.Mark} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (x : X)

local notation "Q₀" => TreeJet.table hb S x
local notation "G₀" => Profile.test U s (-(j:ℤ))

variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem weighted_report (Q : Model Ω) (P : Kernel Ω I) (f : I → Direction)
    (Z : Ω → Direction) :
    Q.law (report P f * Z) =
      ∑ i, Q.law ((C ∘ (fun a => P.prob a i)) * Z) * f i := by
  simp only [Model.law,Pi.mul_apply,report,Function.comp_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include hc in
theorem ambient_hole {D : Finset Site} (h : D ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X) (f : (↥D → A) → ℝ) :
    hole U s j V x y c f =
      (Q₀).law ((C ∘ (f ∘ project h)) * Relay.center Q₀ (V x y ∘ crop hv)) := by
  rw [Relay.center_read,Density.larger U s j hc V x y c f (union_subset hv h)]
  rfl

include hc in
theorem ambient_read {D : Finset Site} (h : D ⊆ S) (f : (↥D → A) → ℝ) :
    G₀ f x = (Q₀).raw (f ∘ project h) := by
  rw [table_raw, hc h f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
