module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Plus

/-! A unit first descendant and its radial channel constructed on
the same realized law as the scalar magnetic channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x : Point 2} {i j k : Fin 3}

open Neutral.Angular (step)
open NonGaussian (betaChi)
open Crossing (Spectrum)

theorem Geometry.descendant (h : Geometry K Δ)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (h₀ : 0 < Δ) (hΔ : Δ < 1) (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
    (i : Fin 3) : ∃ v ∈ axial K Δ i, Eigen (magneticExtension K) Δ (Δ+1) v ∧
      ⟪v,v⟫_ℝ = 1 ∧ axial K Δ i ≤ sector (Δ+1) v := by
  have hl := h.slope (pole_ne i) (pole_inside i)
  have hp : 4 * Δ * radius (location i) ^ 2 ≠ 0 := by rw [pole_radius]; positivity
  obtain ⟨d,hd,v,hv,he,hn⟩ := (h.axial_stable i).detect h.conformal h.bounded hf
    (by positivity) (h.pole_axial i) hl hp
  obtain rfl := (axial_energy h hf hΔ hs hv he hd hn).1
  exact (h.axial_stable i).line h.conformal h.bounded hf hv he hn
    fun _ hd _ hy hm => axial_line h hf hΔ hs hv he hn hy hm hd

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {μ : Spectrum} {E : Type}

theorem minus (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν S f u Q)
    (d : Bond.Radial Q Δ μ) (valid : Option E → Prop)
    (y : Option E → Magnetic d.K Δ) (hy : ∀ a, y a ∈ axial d.K Δ i) :
    ∃ A : Neutral.Channel valid, ∀ k a b, A.gram k a b =
      (step (k-1)^(Δ+1))⁻¹ * ⟪y a,flow (magneticExtension d.K) Δ (step (k-1)) (y b)⟫_ℝ := by
  have hg := geometry hν hf hb h d
  have hs := real_sector hν hS hf h.cluster d hg (full hν hf hb h.cluster d)
  obtain ⟨_,_,hC⟩ := Sphere.count hν hf hb ht
  obtain ⟨v,_,he,hv,hr⟩ := hg.descendant (hC h d (Δ+1)).1 (by linarith only [d.lower])
    (by linarith only [d.upper]) hs i
  have hΔ : 0 ≤ Δ+1 := by linarith only [d.lower]
  exact ⟨_,channel_gram hg.conformal hg.bounded he hΔ hv valid y (fun a => hr (hy a))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
