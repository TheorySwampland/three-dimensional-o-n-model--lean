module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Limit

/-! Read the moving source against the physical outer dipole at every
fixed enlargement on the same dyadic inverse orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (vacuum)

namespace Detector

variable {p C M E η : ℝ} {n : ℕ} {φ : ℕ → ℕ} {v : ℕ → Magnetic K Δ} {P : FieldLaw 2}
    {hS : IsRawField S} {t : Spacing}

theorem Matched.converges (hf : Matched hS a z Δ L G u)
    (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (g : Chart μ K Δ) (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hK : Dose.Leg.Geometry K Δ) (hv : ⟪v 0,vacuum K Δ⟫_ℝ = 0)
    (ho : Reheat.Orbit P G η) (hy : Tendsto (zoom P G ∘ u) atTop (𝓝 Y))
    (h₁ : 1 ≤ t.val) :
    Tendsto (measured L G H Correlation.outer r u w t.val ∘ φ) atTop
      (𝓝 (Wedge.window K Δ (flow (magneticExtension K) Δ t.val⁻¹ (v 0)))) := by
  have he (l) := Moving.limit hS h hs g ha hb ht hC hφ hr
    (remote_place (remote l) Δ h₁) 0
  have h' := (ratio ho ht.large hy hs t).comp hφ.tendsto_atTop
  have hx := (((he 0).add (he 1)).div_const 2).div h' one_ne_zero
  rw [div_one,← scaled hK hv h₁] at hx
  refine hx.congr' ?_
  filter_upwards [h'.eventually_ne one_ne_zero] with i hi
  simp only [Pi.div_apply,Function.comp_apply] at hi ⊢
  rw [hf.read,mul_div_cancel_left₀ _ hi]

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
