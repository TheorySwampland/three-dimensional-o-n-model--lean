module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Channel

/-! The even half-turn channel for the first real color uses the
magnetic Hilbert space of the specified cluster law. No spectral
assumption on its orthogonal complement is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open NonGaussian (betaChi)
open Crossing (Spectrum)
open Neutral.Angular (step)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ} {μ : Spectrum} {E : Type}

theorem plus (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (h : Uniqueness.Realizes ν S f u Q)
    (d : Bond.Radial Q Δ μ) (valid : Option E → Prop)
    (y : Option E → Magnetic d.K Δ) (hy : ∀ a, y a ∈ realSpan d.K Δ) :
    ∃ A : Neutral.Channel valid, ∀ k a b, A.gram k a b =
      (step (k-1)^Δ)⁻¹ * ⟪y a,flow (magneticExtension d.K) Δ (step (k-1)) (y b)⟫_ℝ := by
  have hg := geometry hν hf hb h d
  have hh := full hν hf hb h.cluster d
  have hn : ⟪Magnet.state d.K Δ 0,Magnet.state d.K Δ 0⟫_ℝ = 1 := by
    rw [orthonormal_iff_ite.mp hg.orthonormal,ite_eq_left rfl]
  have hΔ : 0 ≤ Δ := by linarith only [d.lower]
  have hx (a) := real_sector hν hS hf h.cluster d hg hh (hy a)
  exact ⟨_,channel_gram hg.conformal hg.bounded (hg.eigen 0) hΔ hn valid y hx⟩

theorem axis_limit (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (h : Uniqueness.Realizes ν S f u Q)
    (d : Bond.Radial Q Δ μ) {x : Magnetic d.K Δ} (hx : x ∈ realSpan d.K Δ) :
    Tendsto (fun t => Layer.normalized (magneticExtension d.K) Δ t x) (𝓝[>] 0)
      (𝓝 (⟪x,Magnet.state d.K Δ 0⟫_ℝ • Magnet.state d.K Δ 0)) := by
  have hg := geometry hν hf hb h d
  have hh := full hν hf hb h.cluster d
  exact limit hg.conformal hg.bounded (hg.eigen 0) (by linarith only [d.lower])
    (real_sector hν hS hf h.cluster d hg hh hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
