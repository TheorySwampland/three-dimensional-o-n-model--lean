module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Covariance

/-! Read the integrated physical covariance at one dyadic radius. The
four-point integrand now lives on the same reference support for all k. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}

def integrand (K : Kernel 2) (Δ : ℝ) (A H : Dipole) (k : ℕ) (w : Layout) :=
  mass A H w * dyadic K Δ w.1 w.2 k

theorem transform (hc : Conformal K Δ) (k : ℕ)
    (hs : ∀ w : Layout, mass A H w ≠ 0 → Shell w.1 w.2) (w : Layout) :
    integrand K Δ A H k w =
      ((2:ℝ)^k)^(2*Δ) * (((2:ℝ)^k)^6 *
        weighted K Δ (A.scale (2^k)) H (stretch (2^k) w)) := by
  let r := (2:ℝ)^k
  have hr : 0 < r := by unfold r; positivity
  have hm : mass (A.scale r) H (stretch r w) = (r^6)⁻¹ * mass A H w := by
    change density (A.scale r) (r • w.1) * density H w.2 = _
    rw [density_scale _ _ hr,mass,mul_assoc]
  change mass A H w * dyadic K Δ w.1 w.2 k = r^(2*Δ) * (r^6 *
    (connected K Δ (r • w.1) w.2 * mass (A.scale r) H (stretch r w)))
  rw [hm]
  by_cases hh : mass A H w = 0
  · simp only [hh,zero_mul,mul_zero]
  have he := scale_connected hc hr ((hs w hh).separated k)
  change mass A H w * ((r⁻¹)^(2*Δ) * connected K Δ w.1 (r⁻¹ • w.2)) = _
  rw [← he]
  field_simp

theorem smear {S : LatticeFamily} (hS : IsRawField S) (hP : P ∈ Reheat.family S)
    (ht : Scales P Δ) (hc : Conformal (Reheat.componentKernel P) Δ) (k : ℕ)
    (hd : Apart (A.scale (2^k)) H) (hs : ∀ w : Layout, mass A H w ≠ 0 → Shell w.1 w.2) :
    Integrable (integrand (Reheat.componentKernel P) Δ A H k) ∧
      ((2:ℝ)^k)^(2*Δ) * dipoleCov P H (A.scale (2^k)) =
        ∫ w, integrand (Reheat.componentKernel P) Δ A H k w := by
  obtain ⟨hi,he⟩ := actual hS hP ht hd
  obtain ⟨hf,hh⟩ := stretch_integral (by positivity : (0:ℝ)<2^k) hi
  rw [funext (transform hc k hs),integral_const_mul,hh,he]
  exact ⟨hf.const_mul _,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
