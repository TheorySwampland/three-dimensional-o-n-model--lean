module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Mode

/-!
# A vector of a band with the decay of its top energy has this energy

A vector of the band up to q decays at most like the power q, and the
readings decay at least like this power. Both bounds are then equalities,
and the vector is an eigenvector of all dilations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Filter
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (Mode)
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q : ℝ} {v : Space G Δ}

/-- Every vector of a finite band is the projection of a finite combination of words. -/
theorem exists_combination (hf : FiniteDimensional ℝ (Band G Δ q)) (hv : v ∈ Band G Δ q) :
    ∃ f : Word →₀ ℝ, ∀ w ∈ Band G Δ q, ⟪w, lift G Δ f⟫ = ⟪w, v⟫ := by
  let P := (Band G Δ q).orthogonalProjectionOnto
  let T : (Word →₀ ℝ) →ₗ[ℝ] Band G Δ q := P.toLinearMap.comp (lift G Δ)
  have hP : Function.Surjective P := fun w =>
    ⟨w, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  have hd : DenseRange T := hP.denseRange.comp (dense_lift G Δ) P.continuous
  have hr : LinearMap.range T = ⊤ := by
    have hc := (LinearMap.range T).isClosed_of_finiteDimensional
    have ht := Submodule.dense_iff_topologicalClosure_eq_top.mp
      (show Dense (LinearMap.range T : Set (Band G Δ q)) from hd)
    rwa [hc.submodule_topologicalClosure_eq] at ht
  obtain ⟨f, he⟩ := LinearMap.range_eq_top.mp hr ⟨v, hv⟩
  refine ⟨f, fun w hw => ?_⟩
  have h₁ := (Band G Δ q).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hw⟩ (lift G Δ f)
  exact h₁.symm.trans (congrArg (fun u : Band G Δ q => ⟪w, (u : Space G Δ)⟫) he)

theorem mode_of_decay (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ q)) (hv : v ∈ Band G Δ q)
    (hd : ∀ b : Word, ∃ C : ℝ, ∀ s, UnitRadius s → |⟪v, flow G Δ s (vector G Δ b)⟫| ≤ C * s ^ q) :
    Mode G Δ q v := by
  choose C hC using hd
  obtain ⟨f, hf'⟩ := exists_combination hf hv
  let A := ∑ b ∈ f.support, |f b| * C b
  have hlift : lift G Δ f = ∑ b ∈ f.support, f b • vector G Δ b := by
    conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [vector, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h₁ (s : ℝ) (hs : UnitRadius s) : ⟪v, flow G Δ s v⟫ ≤ A * s ^ q := by
    rw [← flow_symm hc hb hs, ← hf' _ (band_invariant hc hb hs q v hv), flow_symm hc hb hs, hlift,
      map_sum, inner_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [map_smul, real_inner_smul_right, mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC b s hs) (abs_nonneg _)
  have hs (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      ‖flow G Δ r v‖ ^ 2 = ⟪flow G Δ 1 v, flow G Δ (r * r) v⟫ := by
    rw [flow_one hc hb, ← real_inner_self_eq_norm_sq, flow_inner hc hb ⟨hr, hr'⟩ ⟨hr, hr'⟩]
  have hpow (r : ℝ) (hr : 0 < r) : (r * r) ^ q = r ^ (q + q) := by
    rw [Real.mul_rpow hr.le hr.le, Real.rpow_add hr]
  have h₂ (r : ℝ) (hr : UnitRadius r) : ‖flow G Δ r v‖ ^ 2 ≤ ‖v‖ ^ 2 * r ^ (q + q) := by
    have h := growth (fun r => flow G Δ r v) (q + q) ⟨A, fun r hr hr' => by
      rw [hs r hr hr', flow_one hc hb, ← hpow r hr]
      exact h₁ _ (UnitRadius.mul ⟨hr, hr'⟩ ⟨hr, hr'⟩)⟩ hs hr.1 hr.2
    rwa [flow_one hc hb] at h
  have h₃ (r : ℝ) (hr : UnitRadius r) : ‖flow G Δ r v‖ ^ 2 = ‖v‖ ^ 2 * r ^ (q + q) := by
    refine le_antisymm (h₂ r hr) ?_
    have h := band_estimate hc hb hv hr v
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
    have hp := Real.rpow_pos_of_pos hr.1 q
    have hn : ‖v‖ * r ^ q ≤ ‖flow G Δ r v‖ := by
      rcases (norm_nonneg v).eq_or_lt with h₀ | h₀
      · rw [← h₀, zero_mul]
        exact norm_nonneg _
      · rw [Real.rpow_neg hr.1.le, sq, mul_assoc] at h
        have h' := le_of_mul_le_mul_left h h₀
        rwa [← div_eq_inv_mul, le_div_iff₀ hp] at h'
    have h' := pow_le_pow_left₀ (by positivity) hn 2
    rwa [mul_pow, sq (r ^ q), ← Real.rpow_add hr.1] at h'
  intro t ht
  have ht₂ := ht.sqrt
  have hq : (Real.sqrt t) ^ (q + q) = t ^ q := by
    rw [← hpow _ ht₂.1, Real.mul_self_sqrt ht.1.le]
  have h₄ : ⟪v, flow G Δ t v⟫ = ‖v‖ ^ 2 * t ^ q := by
    rw [← flow_norm_sq hc hb ht, h₃ _ ht₂, hq]
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, h₃ t ht,
    real_inner_smul_right, real_inner_comm, h₄, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.rpow_add ht.1]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
