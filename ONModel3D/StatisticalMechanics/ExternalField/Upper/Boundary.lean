module

public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary

/-! Any unit exterior changes a nonnegative expectation in a cube by
at most a surface factor relative to the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

open PhaseDiagram PhaseDiagram.Pressure

variable {b : Site → SpinSpace N} {r : ℕ}

theorem norm_field_le (hb : ∀ x, ‖b x‖ ≤ 1) (Λ : Finset Site) (η : Pattern N Λ) (x : Site) :
    ‖field Λ b η x‖ ≤ 1 := by
  by_cases hx : x ∈ Λ
  · rw [field,dite_eq_left hx]
    exact (norm_eq_of_mem_sphere _).le
  · rw [field,dite_eq_right hx]
    exact hb x

theorem abs_bond_le (hb : ∀ x, ‖b x‖ ≤ 1) (Λ : Finset Site) (η : Pattern N Λ) (x y : Site) :
    |⟪field Λ b η x,field Λ b η y⟫_ℝ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  exact (mul_le_mul (norm_field_le hb Λ η x) (norm_field_le hb Λ η y) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

theorem bond_core_eq (η : Pattern N (box (r+1))) (b c : Site → SpinSpace N) {e : LatticeBond}
    (he : e ∈ core r) :
    ⟪field (box (r+1)) b η e.1,field (box (r+1)) b η (e.1 + Pi.single e.2 1)⟫_ℝ =
      ⟪field (box (r+1)) c η e.1,field (box (r+1)) c η (e.1 + Pi.single e.2 1)⟫_ℝ := by
  have hx := (Finset.mem_product.mp he).1
  have hy := (step_mem_box_succ hx e.2).1
  simp only [field,dite_eq_left (box_succ r hx),dite_eq_left hy]

/-- The logarithms of two weights differ on the shell only. -/
theorem weight_le (β : ℝ) (r : ℕ) {b c : Site → SpinSpace N} (hb : ∀ x, ‖b x‖ ≤ 1)
    (hc : ∀ x, ‖c x‖ ≤ 1) (η : Pattern N (box (r+1))) :
    weight β (box (r+1)) b η ≤
      Real.exp (124 * |β| * ((box (r+1) \ box r).card : ℝ)) * weight β (box (r+1)) c η := by
  let Λ := box (r+1)
  let g (b : Site → SpinSpace N) (e : LatticeBond) :=
    ⟪field Λ b η e.1,field Λ b η (e.1 + Pi.single e.2 1)⟫_ℝ
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, g b e) ≤
    _ * Real.exp (β * ∑ e ∈ incidentBonds Λ, g c e)
  rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,← mul_sub,← Finset.sum_sub_distrib,
    ← Finset.sum_sdiff (core_subset r),
    Finset.sum_eq_zero (s := core r) (fun e he => sub_eq_zero.mpr (bond_core_eq η b c he)),
    add_zero]
  have hs : |∑ e ∈ shell r, (g b e - g c e)| ≤ 2 * ((shell r).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun e _ => ?_).trans_eq (by
      rw [nsmul_eq_mul,mul_comm])
    refine (abs_sub _ _).trans ?_
    have h₁ := abs_bond_le hb Λ η e.1 (e.1 + Pi.single e.2 1)
    have h₂ := abs_bond_le hc Λ η e.1 (e.1 + Pi.single e.2 1)
    linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
    (Infrared.shell_card_le_boundary r) zero_le_two)) (abs_nonneg β)).trans_eq ?_
  ring

theorem expectation_le_free (β : ℝ) (e : Spin N) (h : ℝ) (r : ℕ) (hb : ∀ x, ‖b x‖ ≤ 1)
    {F : Pattern N (box (r+1)) → ℝ} (hF : Continuous F) (hp : ∀ η, 0 ≤ F η) :
    fieldExpectation β e h (box (r+1)) b F ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        fieldExpectation β e h (box (r+1)) 0 F := by
  let Λ := box (r+1)
  let K := Real.exp (124 * |β| * ((box (r+1) \ box r).card : ℝ))
  let q (c : Site → SpinSpace N) (η : Pattern N Λ) :=
    Real.exp (fieldEnergy e h Λ η) * weight β Λ c η
  have hK : 0 < K := Real.exp_pos _
  have hq (c) : Continuous (q c) :=
    (continuous_fieldEnergy e h Λ).rexp.mul (continuous_weight β Λ c)
  have hi {G : Pattern N Λ → ℝ} (hG : Continuous G) : Integrable G (reference N Λ) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz (c) : 0 < ∫ η, q c η ∂reference N Λ := by
    have hl : (fun η => Real.exp (Real.log (q c η))) = q c :=
      funext fun η => Real.exp_log (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hh := integral_exp_pos (μ := reference N Λ) (f := fun η => Real.log (q c η))
      (by rw [hl]; exact hi (hq c))
    rwa [hl] at hh
  have h0 (x : Site) : ‖(0 : Site → SpinSpace N) x‖ ≤ 1 := by simp
  have hle {c d : Site → SpinSpace N} (hc : ∀ x, ‖c x‖ ≤ 1) (hd : ∀ x, ‖d x‖ ≤ 1) (η) :
      q c η ≤ K * q d η :=
    (mul_le_mul_of_nonneg_left (weight_le β r hc hd η) (Real.exp_pos _).le).trans_eq
      (mul_left_comm _ _ _)
  have h₁ : (∫ η, F η * q b η ∂reference N Λ) ≤ K * ∫ η, F η * q 0 η ∂reference N Λ := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hF.mul (hq b))) ((hi (hF.mul (hq 0))).const_mul K) fun η =>
      (mul_le_mul_of_nonneg_left (hle hb h0 η) (hp η)).trans_eq (mul_left_comm _ _ _)
  have h₂ : (∫ η, q 0 η ∂reference N Λ) ≤ K * ∫ η, q b η ∂reference N Λ := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hq 0)) ((hi (hq b)).const_mul K) (hle h0 hb)
  have h₃ : 0 ≤ ∫ η, F η * q 0 η ∂reference N Λ :=
    integral_nonneg fun η => mul_nonneg (hp η) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hKK : Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) = K * K := by
    rw [← Real.exp_add]
    ring_nf
  rw [fieldExpectation_quotient,fieldExpectation_quotient,hKK]
  change (∫ η, F η * q b η ∂reference N Λ) / (∫ η, q b η ∂reference N Λ) ≤
    K * K * ((∫ η, F η * q 0 η ∂reference N Λ) / ∫ η, q 0 η ∂reference N Λ)
  rw [div_le_iff₀ (hz b)]
  refine h₁.trans ?_
  have h₄ : 1 ≤ K * (∫ η, q b η ∂reference N Λ) / ∫ η, q 0 η ∂reference N Λ :=
    (one_le_div (hz 0)).mpr h₂
  refine (le_mul_of_one_le_right (mul_nonneg hK.le h₃) h₄).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper
end
