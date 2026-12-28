module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul

/-! Smoothly truncate a signed probe at physical distance three times
the inverse smoothing scale. The uniform bounds only use derivatives
of the mask of order at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical QFTInfra.Foundation OrderedPhase.Wick

variable (s : Spacing) (p : RealTest)

def truncate : RealTest := testMul (Dilation.probe s plateau) p

theorem truncate_apply (x : Point 2) :
    truncate s p x = plateau (s.val • x) * p x :=
  testMul_apply _ _ _

theorem compact : HasCompactSupport ⇑(truncate s p) :=
  hasCompactSupport_testMul_left
    ((show HasCompactSupport ⇑plateau from plateauBump.hasCompactSupport).comp_homeomorph
      (Dilation.space s).toHomeomorph) p

theorem inside {x : Point 2} (hx : s.val * ‖x‖ ≤ 2) : truncate s p x = p x := by
  have h : ‖s.val • x‖ ≤ 2 := by rw [norm_smul, Real.norm_of_nonneg s.property.le]; exact hx
  rw [truncate_apply, plateau_one h, one_mul]

theorem outside {x : Point 2} (hx : 3 ≤ s.val * ‖x‖) : truncate s p x = 0 := by
  rw [truncate_apply, show plateau (s.val • x) = 0 by
    apply plateauBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg s.property.le]
    exact hx, zero_mul]

theorem plateau_norm (x : Point 2) : ‖plateau x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (plateau_nonneg _)]
  exact plateauBump.le_one

theorem dominated (x : Point 2) : ‖truncate s p x‖ ≤ ‖p x‖ := by
  rw [truncate_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (plateau_norm _)

theorem seminorm_le (k : ℕ) :
    SchwartzMap.seminorm ℝ k 0 (truncate s p) ≤ SchwartzMap.seminorm ℝ k 0 p := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _)
  intro x
  rw [norm_iteratedFDeriv_zero]
  exact (mul_le_mul_of_nonneg_left (dominated s p x) (by positivity)).trans
    (SchwartzMap.norm_pow_mul_le_seminorm ℝ p k x)

theorem size_le : testSize (truncate s p) ≤ testSize p := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) ?_
  rintro ⟨k, n⟩ h
  have hn : n = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp h).2
  subst n
  exact (seminorm_le s p k).trans (Seminorm.le_finset_sup_apply (x := p)
    (p := fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) h)

theorem size_bound {g : RealTest} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, (1 + ‖x‖) ^ 4 * ‖g x‖ ≤ B) : testSize g ≤ B := by
  refine Seminorm.finset_sup_apply_le hB ?_
  rintro ⟨k, n⟩ h
  have hn : n = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp h).2
  have hk : k ≤ 4 := (Finset.mem_Iic.mp h).1
  subst n
  refine SchwartzMap.seminorm_le_bound _ k 0 _ hB fun x => ?_
  rw [norm_iteratedFDeriv_zero]
  have h' : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hk)
  exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans (hg x)

theorem mask_lipschitz :
    ∃ M : ℝ, 0 < M ∧ ∀ (s : Spacing) (x y : Point 2),
      ‖plateau (s.val • x) - plateau (s.val • y)‖ ≤ M * s.val * ‖x - y‖ := by
  obtain ⟨M, hM, h⟩ := exists_test_lipschitz_bound plateau
  refine ⟨M, hM, fun s x y => ?_⟩
  simpa only [← smul_sub, norm_smul, Real.norm_of_nonneg s.property.le, mul_assoc] using
    h (s.val • x) (s.val • y)

theorem lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ (s : Spacing), s.val ≤ 1 → ∀ (x y : Point 2),
      ‖truncate s p x - truncate s p y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨M, hM, hm⟩ := mask_lipschitz
  obtain ⟨K, hK, hk⟩ := exists_test_lipschitz_bound p
  let D := SchwartzMap.seminorm ℝ 0 0 p
  have hD : 0 ≤ D := apply_nonneg _ _
  refine ⟨K + M * D, by positivity, fun s hs x y => ?_⟩
  rw [truncate_apply, truncate_apply, show ∀ a b c d : ℝ, a * b - c * d =
      a * (b - d) + (a - c) * d by intros; ring, add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (plateau_norm _)).trans (hk x y)) ?_
  refine (mul_le_mul (hm s x y) (SchwartzMap.norm_le_seminorm ℝ p y)
    (norm_nonneg _) ((norm_nonneg _).trans (hm s x y))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hs) hD) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
