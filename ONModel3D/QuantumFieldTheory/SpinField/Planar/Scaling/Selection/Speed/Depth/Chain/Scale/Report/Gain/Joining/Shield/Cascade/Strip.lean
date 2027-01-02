module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Free

/-! An ordered list of bounded magnetic observations from the innermost radius outwards. The prefix at index j includes observation j. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2

def history {X : Type} (f : ℕ → X → ℝ) (j : ℕ) (x : X) := ∏ i ∈ Finset.range (j+1), f i x

theorem history_zero {V : Type} (f : ℕ → V → ℝ) : history f 0 = f 0 := by
  funext x
  simp [history]

theorem history_succ {V : Type} (f : ℕ → V → ℝ) (j : ℕ) :
    history f (j+1) = history f j * f (j+1) := by
  funext x
  exact Finset.prod_range_succ (fun i => f i x) (j+1)

structure Strip (T : ℝ) where
  count : ℕ
  positive : 0 < count
  radius : ℕ → Spacing
  test : ℕ → Φ → ℝ
  growth : ∀ j, j+1 < count → T * (radius j).val ≤ (radius (j+1)).val
  annular : ∀ j, j < count →
    Measurable[info (region (radius j) ∩ beyond 0 ((radius j).val/8))] (test j)
  range : ∀ j, j < count → ∀ ω, test j ω ∈ Set.Icc (0:ℝ) 1

def Rare {T : ℝ} (μ : FieldLaw 2) (a : Strip T) (η : ℝ) :=
  ∀ j, j < a.count → (∫ ω, a.test j ω ∂μ.toMeasure) ≤ η

structure Mirror (μ : FieldLaw 2) (r : Spacing) (θ : Φ → Φ) : Prop where
  law : MeasurePreserving θ μ.toMeasure μ.toMeasure
  twice : Function.Involutive θ
  support : ∀ f : Φ → ℝ, Measurable[info (region r)] f →
    Measurable[info (beyond 0 r.val)] (f ∘ θ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
