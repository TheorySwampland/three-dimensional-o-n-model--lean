module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Reading

/-! Polar calibration with the relative entropy retained in the
readout used for the angular comparison. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Set Filter MeasureTheory
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Latitude (belt)
open Refined.Dyadic (region)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}

def Entropy (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Select.Selected G (ξ T) t → ∀ θ ∈ belt, ∀ d ∈ offsets,
    ∀ᵐ r : ℝ, (θ,r) ∈ patch →
      Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.polar (θ,r) (r+d)) →
      region G (ξ T) t (θ,r) (Bow.polar (θ,r) (r+d)) -
        Corner.Mix.reading (Table.net G (θ,r) (Bow.polar (θ,r) (r+d))) (ξ T) G.vacuum =
        excess G ξ F Δ T (r+d)

theorem Law.entropy (h : Law G ξ F Δ) (hx : ∀ T, ‖ξ T‖ = 1) : Entropy G ξ F Δ := by
  filter_upwards [h] with T hT t ht θ hθ d hd
  filter_upwards [hT t ht θ hθ d hd] with r hr hz ha
  rw [hr hz ha,Corner.Mix.reading_unit (hx T),Table.net,placed,mapped hz (interior hz.2 hd)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
