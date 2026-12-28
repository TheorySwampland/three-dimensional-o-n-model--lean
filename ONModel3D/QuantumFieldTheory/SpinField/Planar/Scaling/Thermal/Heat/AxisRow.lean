module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.AxisLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Secant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spectrum

/-! Split the axial lattice separation into a fixed part and a
variable part. The fixed part controls the norm of the spectral
power on the shifted right half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis

open Critical Collision Filter NonGaussian
open Critical.Drop (axial)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed.Construction.Transfer (diagonal)
open scoped Topology

def node (N : ℝ) (b : ℕ) : ℂ := ↑((b:ℝ) / N - 1/2)

theorem row (ν : State) (d : ℕ) {N a K : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F half ∧ (∀ z ∈ half, ‖F z‖ ≤ K) ∧
      (Drop.Regular ν → a * axial ν d ≤ K → ∀ b : ℕ, 0 < b →
        F (node N b) = ↑(a * axial ν (d+b))) := by
  by_cases h : Drop.Regular ν ∧ a * axial ν d ≤ K
  case neg =>
    refine ⟨fun _ => 0,differentiableOn_const _,fun _ _ => by simpa using hK,?_⟩
    exact fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  have hF := spinSignal_local ν (Drop.first 2) 0
  have hs : ({0} : Set Site) ⊆ {z | -(d:ℤ) ≤ (Normal.axis 0).ht z} := by
    rw [Set.singleton_subset_iff]
    simp
  obtain ⟨P,hd,hb,he⟩ := diagonal (Normal.axis 0) h.1.reflection
    (Set.finite_singleton 0) hs hF
  simp only [Drop.pair_plane h.1 (Pi.zero_apply 0), sub_self, Drop.planeValue_zero,
    Nat.add_zero] at hb he
  let L (z : ℂ) := (z+((1/2:ℝ):ℂ))*N
  have hp (z : ℂ) (hz : z ∈ half) : 0 < (L z).re := by
    simp only [L,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.add_re]
    change -(1/2:ℝ) < z.re at hz
    exact mul_pos (by linarith) hN
  refine ⟨fun z => a * P (L z),fun z hz => ?_,fun z hz => ?_,fun _ _ b hb' => ?_⟩
  · exact ((hd _ (hp z hz)).comp z (show DifferentiableAt ℂ L z by unfold L; fun_prop) |>.const_mul
      (a:ℂ)).differentiableWithinAt
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (hb _ (hp z hz)) ha).trans h.2
  · have hL : L (node N b) = b := by
      unfold L node
      push_cast
      rw [sub_add_cancel,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hN.ne')]
    simp only [hL,he b hb',Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis
