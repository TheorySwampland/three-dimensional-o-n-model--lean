module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Compact

/-!
# Successive integer energy cutoffs

The quadratic form at any radius is bounded by the contributions of
successive projected lengths plus a remainder decaying geometrically.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ}

theorem cutoff_form (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hp : 0 ≤ p) [FiniteDimensional ℝ (Band G Δ p)]
    (x : Space G Δ) :
    ⟪x,flow G Δ t x⟫_ℝ ≤
      ⟪(Band G Δ p).starProjection x,flow G Δ t ((Band G Δ p).starProjection x)⟫_ℝ +
      t^p * ‖x‖^2 := by
  let V := Band G Δ p
  let A := flow G Δ t
  have hmem : A (V.starProjection x) ∈ V :=
    band_invariant hc ho ht _ _ (V.orthogonalProjectionOnto x).property
  have horth : ⟪x - V.starProjection x,A (V.starProjection x)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem (Submodule.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_left,sub_eq_zero] at horth
  rw [← horth,add_comm,← sub_le_iff_le_add,← inner_sub_right]
  let B := A - A.comp V.starProjection
  have h := (B.le_of_opNorm_le (cutoff_error hc ho ht hp) x)
  change ⟪x,B x⟫_ℝ ≤ _
  refine (le_abs_self _).trans ((abs_real_inner_le_norm x (B x)).trans ?_)
  rw [sq,← mul_assoc,mul_comm (t^p),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg x)

theorem layers (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : UnitRadius t) [∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p)]
    (n : ℕ) (x : Space G Δ) :
    ⟪x,flow G Δ t x⟫_ℝ ≤
      (∑ j ∈ Finset.range n, t^j * ‖(Band G Δ ((j+1 : ℕ) : ℝ)).starProjection x‖^2) +
      t^n * ‖x‖^2 := by
  induction n generalizing x with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,one_mul,
      ← flow_norm_sq hc ho ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (flow_contract hc ho ht.sqrt x) 2
  | succ n ih =>
    let V := Band G Δ ((n+1 : ℕ) : ℝ)
    have h := cutoff_form hc ho ht (Nat.cast_nonneg (n+1)) x
    rw [Real.rpow_natCast] at h
    refine h.trans (add_le_add_left ?_ _)
    rw [Finset.sum_range_succ]
    refine (ih (V.starProjection x)).trans (add_le_add_left ?_ _)
    refine Finset.sum_le_sum fun j hj => le_of_eq ?_
    have hsub : Band G Δ ((j+1 : ℕ) : ℝ) ≤ V :=
      band_mono (Nat.cast_le.mpr (Nat.succ_le_succ (Finset.mem_range.mp hj).le))
    have he := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hsub) x
    rw [ContinuousLinearMap.comp_apply] at he
    rw [he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
