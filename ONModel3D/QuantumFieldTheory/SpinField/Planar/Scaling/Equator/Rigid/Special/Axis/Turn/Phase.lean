module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Orbit
import Mathlib.Tactic.Ring

/-! The scalar spectral phase of the affine boost has an odd and an even coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open Critical.Rotation (EnergyPoint Plane)
open NonzeroQFT (coordinateSpectralCone)
open Real Set

/-- Pair the shifted spacetime coordinates with the energy and the two momenta. -/
def phase (θ t s : ℝ) (p : ℝ × Plane) (z : EnergyPoint) : ℝ :=
  let y := coordinates t θ s p.1 (p.2 0) (p.2 1)
  y.1 * z.1 + y.2.1 * z.2 0 + y.2.2 * z.2 1

/-- The coefficient of the odd part of the phase. -/
def slope (θ t : ℝ) (p : ℝ × Plane) (z : EnergyPoint) : ℝ :=
  t/2 * z.1 + cos θ * (p.2 0 * z.1 + (p.1-t/2) * z.2 0) +
    sin θ * (p.2 1 * z.1 + (p.1-t/2) * z.2 1)

/-- The coefficient of the even part after subtracting the value at zero. -/
def evenPart (θ t : ℝ) (p : ℝ × Plane) (z : EnergyPoint) : ℝ :=
  (p.1-t/2) * z.1 + (p.2 0 * cos θ + p.2 1 * sin θ + t/2) *
    (cos θ * z.2 0 + sin θ * z.2 1)

/-- The phase at logarithmic boost parameter zero. -/
def origin (p : ℝ × Plane) (z : EnergyPoint) : ℝ :=
  p.1 * z.1 + p.2 0 * z.2 0 + p.2 1 * z.2 1

theorem phase_eq (θ t s : ℝ) (p : ℝ × Plane) (z : EnergyPoint) :
    phase θ t s p z = origin p z + sinh s * slope θ t p z + (cosh s - 1) * evenPart θ t p z := by
  simp only [phase,coordinates,slope,evenPart,origin]
  ring

private theorem spectral_pair_bound {z : EnergyPoint} (hz : z ∈ coordinateSpectralCone)
    (a b c : ℝ) : |a * z.1 + b * z.2 0 + c * z.2 1| ≤ (|a| + |b| + |c|) * z.1 := by
  have h0 : 0 ≤ z.1 := (abs_nonneg (z.2 0)).trans (hz 0)
  calc
    _ ≤ |a * z.1| + |b * z.2 0| + |c * z.2 1| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h0,add_mul,add_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz 0) (abs_nonneg b)))
        (mul_le_mul_of_nonneg_left (hz 1) (abs_nonneg c))

/-- On compact coordinate windows both phase coefficients are bounded by the energy. -/
theorem phase_bound (θ t : ℝ) {K : Set (ℝ × Plane)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ z ∈ coordinateSpectralCone,
      |slope θ t p z| ≤ C * z.1 ∧ |evenPart θ t p z| ≤ C * z.1 := by
  let A (p : ℝ × Plane) := p.2 0 * cos θ + p.2 1 * sin θ + t/2
  let B (p : ℝ × Plane) := p.1 - t/2
  let S (p : ℝ × Plane) := |A p| + |B p * cos θ| + |B p * sin θ|
  let T (p : ℝ × Plane) := |B p| + |A p * cos θ| + |A p * sin θ|
  have h0 : Continuous (fun p : ℝ × Plane => p.2 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  have h1 : Continuous (fun p : ℝ × Plane => p.2 1) :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_snd
  have hc : Continuous (fun p => max (S p) (T p)) := by
    unfold S T A B
    fun_prop
  obtain ⟨C,hC⟩ := (hK.image hc).bddAbove
  refine ⟨C,fun p hp z hz => ?_⟩
  have hC' : max (S p) (T p) ≤ C := hC ⟨p,hp,rfl⟩
  have hz₀ : 0 ≤ z.1 := (abs_nonneg (z.2 0)).trans (hz 0)
  constructor
  · calc
      |slope θ t p z| = |A p * z.1 + (B p * cos θ) * z.2 0 + (B p * sin θ) * z.2 1| := by
        congr 1
        unfold slope A B
        ring
      _ ≤ S p * z.1 := spectral_pair_bound hz _ _ _
      _ ≤ C * z.1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC') hz₀
  · calc
      |evenPart θ t p z| = |B p * z.1 + (A p * cos θ) * z.2 0 + (A p * sin θ) * z.2 1| := by
        congr 1
        unfold evenPart A B
        ring
      _ ≤ T p * z.1 := spectral_pair_bound hz _ _ _
      _ ≤ C * z.1 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') hz₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
