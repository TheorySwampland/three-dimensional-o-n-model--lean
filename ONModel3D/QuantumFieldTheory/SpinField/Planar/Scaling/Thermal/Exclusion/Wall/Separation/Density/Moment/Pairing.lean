module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Leg

/-! Test the same magnetic radial vector against any real linear
combination of powers of exterior field readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

open Recovery.Block (Inside)

variable {k : ℕ} {g : Fin k → SpinTest 2}

theorem sum_norm (hm : HasProducts Q) (Δ : ℝ) (hg : ∀ i, Inside (outside x r) (g i))
    (c : Fin k → ℝ) (n : Fin k → ℕ) :
    ‖∑ i, c i • power hm Δ (hg i) (n i)‖^2 =
      ∫ ω, (∑ i, c i * (ω (g i))^(n i))^2 ∂Q.toMeasure := by
  let v (i) : Space Q := power hm Δ (hg i) (n i)
  have he (i) : (fun ω => (c i • v i) ω) =ᵐ[Q.toMeasure]
      fun ω => c i * (ω (g i))^(n i) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    exact (power_ae hm Δ (hg i) (n i)).mono fun ω hω => congrArg (c i * ·) hω
  rw [← Submodule.norm_coe,Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  change ‖∑ i, c i • v i‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • v i),
    ae_all_iff.mpr he] with ω hω hx
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hω]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => hx i)

theorem bound (hm : HasProducts Q) (hk : RepresentsCompactMoments Q K)
    (hl : ConformalLaw Q Δ) (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ξ : Magnetic K Δ) (hg : ∀ i, Inside (outside x r) (g i))
    (c : Fin k → ℝ) (n : Fin k → ℕ) :
    (∑ i, c i * ⟪ξ,Current.Lattice.Unique.image K hm Δ x r (power hm Δ (hg i) (n i))⟫)^2 ≤
      (1 + ‖ξ‖^2) * ∫ ω, (∑ i, c i * (ω (g i))^(n i))^2 ∂Q.toMeasure := by
  let F := ∑ i, c i • power hm Δ (hg i) (n i)
  let T := Current.Lattice.Unique.image K hm Δ x r
  have he : |⟪ξ,T F⟫| ≤ ‖ξ‖ * ‖F‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      (norm hm hk hl hc F) (norm_nonneg _))
  have hb := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hb
  rw [← sum_norm hm Δ hg c n]
  simp only [F,T,map_sum,map_smul,inner_sum,real_inner_smul_right] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
