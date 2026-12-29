module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor

/-! A cell reads translates of the same rescaled field. Each child has
the original marginal law, independently of the relative positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m p r : ℕ}
    {Δ a κ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {V : Field 2 → A → ℝ}

def X (Δ : ℝ) (m : ℕ) (i : Site) (V : Field 2 → A → ℝ) (ω : Field 2) :=
  Variation V (child Δ m ω i)

def B (μ : FieldLaw 2) (p : ℕ) (V : Field 2 → A → ℝ) :=
  ∫ ω, Variation V ω ^ p ∂μ.toMeasure

def R (μ : FieldLaw 2) (p : ℕ) (V : Field 2 → A → ℝ) :=
  (∫ ω, Real.sqrt (Variation V ω ^ p) ∂μ.toMeasure)^2

theorem B_nonneg (μ : FieldLaw 2) (p : ℕ) (V : Field 2 → A → ℝ) : 0 ≤ B μ p V :=
  integral_nonneg fun ω => pow_nonneg (variation_nonneg V ω) p

theorem R_nonneg (μ : FieldLaw 2) (p : ℕ) (V : Field 2 → A → ℝ) : 0 ≤ R μ p V :=
  sq_nonneg _

theorem integrable_power (hV : Tangent μ a φ V) (p : ℕ) :
    Integrable (fun ω => Variation V ω ^ p) μ.toMeasure := by
  obtain ⟨C,hC⟩ := hV.bounded
  have hm : Measurable (Variation V) :=
    Finset.measurable_sum _ fun b _ => (hV.measurable b).abs
  refine (integrable_const (C^p)).mono' (hm.pow_const p).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [norm_pow,Real.norm_of_nonneg (variation_nonneg _ _)]
  exact pow_le_pow_left₀ (variation_nonneg _ _) (hC _) _

theorem preserving (hμ : ConformalLaw μ Δ) (m : ℕ) (i : Site) :
    MeasurePreserving (fun ω => child Δ m ω i) μ.toMeasure μ.toMeasure :=
  (Meet.Restart.preserving hμ i).comp (Sensor.preserving hμ m)

theorem integrable_X (hμ : ConformalLaw μ Δ) (hV : Tangent μ a φ V) (m p : ℕ) (i : Site) :
    Integrable (fun ω => X Δ m i V ω ^ p) μ.toMeasure :=
  (preserving hμ m i).integrable_comp_of_integrable (integrable_power hV p)

theorem diagonal (hμ : ConformalLaw μ Δ) (hV : Tangent μ a φ V) (m p : ℕ) (i : Site) :
    (∫ ω, X Δ m i V ω ^ p ∂μ.toMeasure) = B μ p V := by
  have hi := preserving hμ m i
  unfold B
  conv_rhs => rw [← hi.map_eq]
  exact (integral_map hi.measurable.aemeasurable (by
    rw [hi.map_eq]
    exact (integrable_power hV p).aestronglyMeasurable)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture
end
