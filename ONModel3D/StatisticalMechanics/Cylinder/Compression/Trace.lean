module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Rank
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Concentration
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Result

/-! A trace with a contraction in the middle is controlled by the
rank of that contraction and the operator bound on its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression

open Filter MeasureTheory
open Restriction (H)
open Smoothing (average)
open Rotor (orbital)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem contraction (hR : IsType R) (n : ℕ) (x : Carrier d) :
    ‖average (Smoothing.kernel N n) R x‖ ≤ ‖x‖ := by
  have hi := ((Smoothing.continuous_kernel N n).integrable_of_hasCompactSupport
    (μ := Character.haar (H N)) (.of_compactSpace _)).mul_const ‖x‖
  rw [Smoothing.average_apply (Smoothing.continuous_kernel N n) hR]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun h => ?_)).trans_eq ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Smoothing.kernel_nonneg n h), hR.2.2]
  rw [integral_mul_const, Smoothing.kernel_mass, one_mul]

theorem scaled_trace {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (hε : 0 < ε) (hA : ∀ x, ‖A x‖ ≤ ε * ‖x‖) :
    ‖LinearMap.trace ℂ _ A‖ ≤ ε * Module.finrank ℂ V := by
  have hu (x : V) : ‖((ε:ℂ)⁻¹ • A) x‖ ≤ ‖x‖ := by
    rw [LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε, inv_mul_le_iff₀ hε]
    exact hA x
  have ht := Projected.trace_le _ hu
  rwa [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
    inv_mul_le_iff₀ hε] at ht

theorem ranked (T A U : Module.End ℂ (Carrier d)) (hε : 0 < ε)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hT : ∀ x ∈ LinearMap.range A, ‖T x‖ ≤ ε * ‖x‖) :
    ‖LinearMap.trace ℂ _ (T * A * U)‖ ≤ ε * Module.finrank ℂ (LinearMap.range A) := by
  let f := A.rangeRestrict.comp U
  let g := T.comp (LinearMap.range A).subtype
  change ‖LinearMap.trace ℂ _ (g.comp f)‖ ≤ _
  rw [LinearMap.trace_comp_comm']
  refine scaled_trace _ hε fun x => ?_
  exact (hA (U (T x.val))).trans ((hU _).trans (hT _ x.property))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression
end
