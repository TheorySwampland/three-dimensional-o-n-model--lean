module

public import ONModel3D.StatisticalMechanics.LayerBridge.Cut
public import ONModel3D.StatisticalMechanics.LayerBridge.Power
import Mathlib.Tactic.Ring

/-! The finite-section cut estimate of ising-ii/lateral.md, lines 46–55.
For a positive kernel integral, the uniform logarithmic error does not
increase under integration. Each additional step contributes one cut. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {S B J : Finset Site} {β C : ℝ}

private theorem positive_reference (F : C(Pattern N B,ℝ)) (hf : ∀ x, 0 < F x) :
    0 < ∫ x, F x ∂reference N B := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (⇑F)) (fun x => (hf x).ne'), measure_univ]
  exact zero_lt_one

private theorem log_reference_le (F G : C(Pattern N B,ℝ))
    (hf : ∀ x, 0 < F x) (hg : ∀ x, 0 < G x)
    (h : ∀ x, Real.log (F x) - Real.log (G x) ≤ C) :
    Real.log (∫ x, F x ∂reference N B) - Real.log (∫ x, G x ∂reference N B) ≤ C := by
  rw [sub_le_iff_le_add, ← Real.log_exp C,
    ← Real.log_mul (Real.exp_pos _).ne' (positive_reference G hg).ne']
  apply Real.log_le_log (positive_reference F hf)
  rw [← integral_const_mul]
  refine integral_mono (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
  intro x
  apply (Real.log_le_log_iff (hf x) (mul_pos (Real.exp_pos _) (hg x))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (hg x).ne', Real.log_exp]
  exact sub_le_iff_le_add.mp (h x)

theorem log_integral_cut (h : S ⊆ B) (F : C(Pattern N B,ℝ))
    (G : C(Pattern N S,ℝ)) (H : C(Pattern N (B \ S),ℝ))
    (hF : ∀ x, 0 < F x) (hG : ∀ x, 0 < G x) (hH : ∀ x, 0 < H x)
    (hfg : ∀ x, |Real.log (F x) - (Real.log (G (cut h x)) +
      Real.log (H (cut Finset.sdiff_subset x)))| ≤ C) :
    |Real.log (∫ x, F x ∂reference N B) - (Real.log (∫ x, G x ∂reference N S) +
      Real.log (∫ x, H x ∂reference N (B \ S)))| ≤ C := by
  let W := G.comp (cut h) * H.comp (cut Finset.sdiff_subset)
  have hw (x) : 0 < W x := mul_pos (hG _) (hH _)
  have hp (x) : |Real.log (F x) - Real.log (W x)| ≤ C := by
    simpa only [W, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
      Real.log_mul (hG _).ne' (hH _).ne'] using hfg x
  rw [← Real.log_mul (positive_reference G hG).ne' (positive_reference H hH).ne',
    ← Prism.Spectrum.integral_cut h]
  exact abs_sub_le_iff.mpr
    ⟨log_reference_le F W hF hw (fun x => (abs_sub_le_iff.mp (hp x)).1),
      log_reference_le W F hw hF (fun x => (abs_sub_le_iff.mp (hp x)).2)⟩

theorem log_power_cut (hβ : 0 ≤ β) (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J)
    (r : ℕ) (x y : Pattern N B) :
    |Real.log (power (spin N B hβ) r x y) -
      (Real.log (power (spin N S hβ) r (cut h x) (cut h y)) +
        Real.log (power (spin N (B \ S) hβ) r (cut Finset.sdiff_subset x)
          (cut Finset.sdiff_subset y)))| ≤ (r+1:ℝ) * (6 * |β| * J.card) := by
  induction r generalizing y with
  | zero => simpa only [power_zero, Nat.cast_zero, zero_add, one_mul] using
      log_transfer_cut hβ h hJ x y
  | succ r ih =>
    let P {D : Finset Site} (u v : Pattern N D) :=
      (spin N D hβ).T v * power (spin N D hβ) r u
    have hp {D : Finset Site} (u v z : Pattern N D) : 0 < P u v z :=
      mul_pos ((spin N D hβ).T_pos _ _) (power_pos _ _ _ _)
    have he {D : Finset Site} (u v : Pattern N D) :
        power (spin N D hβ) (r+1) u v = ∫ z, P u v z ∂reference N D := by
      rw [power_succ, Transfer.evolve_apply]
      rfl
    rw [he, he, he]
    apply log_integral_cut h (P x y) (P (cut h x) (cut h y))
      (P (cut Finset.sdiff_subset x) (cut Finset.sdiff_subset y)) (hp _ _) (hp _ _) (hp _ _)
    intro z
    simp only [P, ContinuousMap.mul_apply,
      Real.log_mul ((spin _ _ hβ).T_pos _ _).ne' (power_pos _ _ _ _).ne']
    refine le_trans ?_ ((add_le_add (log_transfer_cut hβ h hJ y z) (ih z)).trans_eq ?_)
    · refine le_trans ?_ (abs_add_le _ _)
      exact le_of_eq (congrArg abs (by ring))
    · rw [Nat.cast_succ]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
