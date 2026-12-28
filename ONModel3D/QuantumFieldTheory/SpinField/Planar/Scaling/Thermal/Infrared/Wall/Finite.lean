module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform spectral counting for heated scaling limits. The lattice wall
constant works for all temperatures, all realizing sequences and all
energy cutoffs before choosing any singlet state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Endpoint (outerWidth centers pairing)
open Stress.Insertion.Radial (Word energy)
open Infrared.Endpoint (unit unit_val)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Δ : ℝ}

open QFTInfra.CFT Stress.Insertion Stress.Insertion.Radial
open scoped InnerProductSpace

theorem count :
    ∃ C ≥ (1:ℝ), ∀ {S : LatticeFamily} {P : FieldLaw 2} {Δ : ℝ},
      IsRawField S → P ∈ Reheat.family S → Scales P Δ → 1/2 ≤ Δ →
      Conformal (Reheat.componentKernel P) Δ →
      ∀ p : ℝ, FiniteDimensional ℝ (Radial.Band (magneticExtension (Reheat.componentKernel P)) Δ p) ∧
      (Module.finrank ℝ (Radial.Band (magneticExtension (Reheat.componentKernel P)) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256:ℝ)^(2*p) := by
  obtain ⟨C,hC,he⟩ := uniform Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro S P Δ hS hP hs hΔ hc p
  have hg := Sphere.geometry hS hP hs (by linarith) hc
  obtain ⟨b,a,z,h⟩ := hP
  refine Volume.dimension_of_rate hg.conformal hg.bounded (one_pos.trans_le hC) ?_ p
  have hw : spin (magneticExtension (Reheat.componentKernel P)) = Reheat.componentKernel P :=
    funext fun m => funext (magneticExtension_spin (Reheat.componentKernel P) m)
  rw [hw]
  exact rate hS h hc (one_pos.trans_le hC) he
    (Infrared.Endpoint.inside hS h hs hΔ (adjusted h.fine))
    (Infrared.Endpoint.outside hS h hs hΔ (adjusted h.fine))

variable (hS : IsRawField S) (hP : P ∈ Reheat.family S) (hs : Scales P Δ)
    (hΔ : 1/2 ≤ Δ) (hc : Conformal (Reheat.componentKernel P) Δ)
include hS hP hs hΔ hc

theorem finite (p : ℝ) :
    FiniteDimensional ℝ (Radial.Band (magneticExtension (Reheat.componentKernel P)) Δ p) := by
  obtain ⟨_,_,h⟩ := count
  exact (h hS hP hs hΔ hc p).1

theorem compact {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    IsCompactOperator (flow (magneticExtension (Reheat.componentKernel P)) Δ t) := by
  have hg := Sphere.geometry hS hP hs (by linarith) hc
  exact Volume.flow_compact hg.conformal hg.bounded (finite hS hP hs hΔ hc) ht hu

theorem trace {τ : ℝ} (hτ : 2 * Real.log 256 < τ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (ι : Type*) (e : HilbertBasis ι ℝ (Radial.Space
      (magneticExtension (Reheat.componentKernel P)) Δ)),
      HasSum (fun i => ⟪e i,flow (magneticExtension (Reheat.componentKernel P))
        Δ (Real.exp (-τ)) (e i)⟫_ℝ) q := by
  have hg := Sphere.geometry hS hP hs (by linarith) hc
  obtain ⟨_,_,h⟩ := count
  obtain ⟨q,hq,_,ht⟩ := Volume.heat_hasSum hg.conformal hg.bounded (by norm_num)
    (h hS hP hs hΔ hc) hτ
  exact ⟨q,hq,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
