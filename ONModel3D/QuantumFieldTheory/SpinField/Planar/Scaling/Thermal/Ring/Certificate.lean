module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! The upper bound in particle-vortex-duality/work/mass/certificate.md (1).
Only the enlarged homogeneous graph enters the reflection argument.
The common constant is supplied by the critical exterior pin estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open NonGaussian
open Stress.Fixed.Construction.WallGate (exteriorPin)

/-- The same positive constant bounds all parameters of the
annular reading, including the order of its harmonic. -/
theorem wired_harmonic_upper (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 32 ≤ K → ∀ R : ℕ, 1 ≤ R →
      ∀ β ∈ Set.Ioc 0 betaChi, ∀ j : ℕ,
        wired K R β j ≤ (C * patches K * Real.exp (-((K : ℝ) - 21) * R * m β)) ^ j := by
  obtain ⟨C,hC,hpin⟩ := exteriorPin ht
  refine ⟨C,hC,fun K hK R hR β hβ j => ?_⟩
  refine le_trans (b := wired K R β 1 ^ j) ?_
    (pow_le_pow_left₀ (wired_bound K R hβ.1.le).1.1
      (Certificate.wired_upper hC.le hpin hK hR hβ) j)
  rw [wired_eq K R hβ.1.le, wired_eq K R hβ.1.le, Endpoint.harmonic,
    Endpoint.harmonic, pow_one]
  exact harmonic_le_pow (identify (graph _ K R hβ.1.le)
    (fun x => Endpoint.root K R x.val)) none (some none) j

/-- The original first harmonic uses the homogeneous mass of the band.
No magnetic scaling assumption occurs in this estimate. -/
theorem transfer_of_boundedTwist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 32 ≤ K → Transfer K C := by
  obtain ⟨C,hC,hpin⟩ := exteriorPin ht
  refine ⟨C,hC,fun K hK R hR β hβ => Certificate.wired_upper hC.le hpin hK hR ?_⟩
  exact ⟨lt_of_lt_of_le (half_pos Threshold.betaChi_pos) hβ.1,hβ.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
