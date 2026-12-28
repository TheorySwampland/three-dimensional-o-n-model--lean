module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family

/-! # A bounded symmetric discrete orbit is contractive -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem double (u : ℕ → H)
    (hs : ∀ m n, ⟪u (m+1), u n⟫_ℝ = ⟪u m, u (n+1)⟫_ℝ) (m n : ℕ) :
    ⟪u m, u n⟫_ℝ = ⟪u 0, u (n+m)⟫_ℝ := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [hs, ih, show n + 1 + m = n + (m+1) by omega]

/-- Use a common supremum over all powers. This also deals with a
null initial vector without dividing by its norm. -/
theorem orbit_bound (u : ℕ → H) (hb : ∃ B, ∀ m, ‖u m‖ ≤ B)
    (hs : ∀ m n, ⟪u (m+1), u n⟫_ℝ = ⟪u m, u (n+1)⟫_ℝ) (m : ℕ) :
    ‖u m‖ ≤ ‖u 0‖ := by
  let A := Set.range (fun n => ‖u n‖^2)
  obtain ⟨B, hB⟩ := hb
  have ha : BddAbove A := by
    refine ⟨B^2, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
  have hu (n : ℕ) : ‖u n‖^2 ≤ sSup A := le_csSup ha ⟨n,rfl⟩
  have he : sSup A ≤ (‖u 0‖^2 + sSup A)/2 := by
    refine csSup_le ⟨_, ⟨0,rfl⟩⟩ ?_
    rintro _ ⟨n,rfl⟩
    have ht := sq_nonneg ‖u 0 - u (n+n)‖
    rw [norm_sub_sq_real, ← double u hs n n, real_inner_self_eq_norm_sq] at ht
    linarith only [ht, hu (n+n)]
  exact le_of_sq_le_sq ((hu m).trans (by linarith only [he])) (norm_nonneg _)

variable {ι : Type} [Fintype ι] {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem symmetric_bound {L : ℝ} (hL : 0 < L) (φ : Word → Word) (F : Word → Space G Δ)
    (hb : ∀ a : Word, ∃ B : ℝ, ∀ m : ℕ, ‖F ((φ^[m]) a)‖ ≤ B * L ^ m)
    (hs : ∀ a b, ⟪F (φ a), F b⟫_ℝ = ⟪F a, F (φ b)⟫_ℝ)
    (w : ι → Word) (c : ι → ℝ) :
    ‖combine w c (F ∘ φ)‖ ≤ L * ‖combine w c F‖ := by
  let v := fun m => combine w c (F ∘ (φ^[m]))
  let u := fun m => (L ^ m)⁻¹ • v m
  have hu : ∃ B, ∀ m, ‖u m‖ ≤ B := by
    choose B hB using hb
    refine ⟨∑ j, ‖c j‖ * B (w j), fun m => ?_⟩
    rw [show u m = _ • v m from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hL _)), inv_mul_le_iff₀ (pow_pos hL _)]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hB (w j) m) (norm_nonneg _)).trans_eq (by ring)
  have hv (m n : ℕ) : ⟪v (m+1), v n⟫_ℝ = ⟪v m, v (n+1)⟫_ℝ := by
    unfold v
    rw [inner_combine, inner_combine]
    simp only [Function.comp_apply, Function.iterate_succ_apply', hs]
  have ht (m n : ℕ) : ⟪u (m+1), u n⟫_ℝ = ⟪u m, u (n+1)⟫_ℝ := by
    unfold u
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hv, pow_succ, pow_succ, mul_inv, mul_inv]
    ring
  have h := orbit_bound u hu ht 1
  simp only [u, pow_zero, pow_one, inv_one, one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL] at h
  exact h


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
