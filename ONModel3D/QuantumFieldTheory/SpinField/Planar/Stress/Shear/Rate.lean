module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.AngleRate

/-! Energy data for the magnetic diameter, with no stress insertion.
The ordinary part uses the two-crossing Wick bound and the angular
part uses the local divergence inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

def angularMass (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) : ℝ :=
  Angle.mass (Angle.test (shellState G Δ r))

def centeredMass (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) : ℝ :=
  ‖shellState G Δ r (Angle.e 0)‖ ^ 2 - shellMean Δ ^ 2

private theorem hasDerivAt_centered (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (centeredMass G Δ)
      (2 / r * ⟪shellState G Δ r (Angle.e 0), shellD G Δ r (Angle.e 0)⟫) r := by
  have h := (shellState_derivative hc hr hr' _ (Angle.radius_e 0)).norm_sq
  rw [real_inner_smul_right, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h.sub_const _

theorem radial_energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x) :
    EnergyData (angularMass G Δ) (centeredMass G Δ)
      (fun r => 8 / 9 * Angle.deficit (shellState G Δ r))
      (fun r => 2 / r * Angle.rate (shellState G Δ r) (shellD G Δ r))
      (fun r => 2 / r * ⟪shellState G Δ r (Angle.e 0), shellD G Δ r (Angle.e 0)⟫)
      Δ (8 * (2 : ℝ) ^ (4 * Δ)) := by
  refine ⟨hs.lower, by positivity, ?_⟩
  intro t ht ht'
  have ht₁ : t < 1 := by linarith
  have hi := shellState_isotropic hc ht ht₁
  have hg := shell_gram hc ht ht₁
  have hp := shellState_antipodal hc ht ht₁
  have hloc := Angle.local_bound hg hi (shell_lowering G Δ ht) ht ht'
  let u : Direction := ⟨Angle.e 0, Angle.radius_e 0⟩
  have hb := shell_bound hν hS hs ht ht' u
  have he : centeredMass G Δ t = shellExcess K Δ t u.val := by
    rw [centeredMass, ← real_inner_self_eq_norm_sq, shellExcess,
      ← shellState_inner hc hm ht ht₁ u u]
  rw [← he] at hb
  have hv : HasDerivAt (angularMass G Δ)
      (2 / t * Angle.rate (shellState G Δ t) (shellD G Δ t)) t :=
    Angle.hasDerivAt_mass ht (shellState_smooth hc ht ht₁) (shellD_deriv hc ht ht₁)
  refine ⟨Angle.mass_nonneg _, hb.1, hb.2, mul_nonneg (by positivity) hloc.1,
    mul_nonneg (by norm_num) (Angle.deficit_nonneg hg.regular hi hp), hv,
    hasDerivAt_centered hc ht ht₁, ?_⟩
  have hm' (a : ℝ) : t / 2 * (2 / t * a) = a := by field_simp
  rw [hm', hm']
  exact hloc.2

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
