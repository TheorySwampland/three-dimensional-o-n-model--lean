module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Edge
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The Gaussian variables predict the differences of the lattice spins from
their block averages only weakly, critical-state/work/moderate.md, section
three, items 3 and 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub mean_const_mul mean_const abs_mean_le)

variable {N : ℕ+} {β C B s : ℝ} {ψ : Spin N → ℝ} {k : ℕ} {b : Fin N} {J : Type} [Fintype J]
  {z : J → (Vertex (DyadicTorus k) → Spin N) → ℝ} {K : DyadicTorus k → DyadicTorus k → ℝ}

/-- One coordinate of the lattice spin at `x`. -/
def site {T : Type} (b : Fin N) (x : T) (σ : Vertex T → Spin N) : ℝ := (σ (.inl x)).val b

theorem continuous_site {T : Type} (b : Fin N) (x : T) : Continuous (site (N := N) b x) :=
  (continuous_value b).comp (continuous_apply (Sum.inl x))

theorem abs_site_le {T : Type} (b : Fin N) (x : T) (σ : Vertex T → Spin N) :
    |site b x σ| ≤ 1 := abs_value_le _ _


theorem slope_eq (b : Fin N) (g : DyadicTorus k × Fin 3 → ℝ) (σ : Vertex (DyadicTorus k) → Spin N) :
    slope (fun t : Spin N => t.val b) g (fun x => σ (.inl x)) = across g fun x => site b x σ := rfl

private theorem abs_gap_le {T : Type} [Fintype T] (K : T → T → ℝ) {f : T → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : T) : |gap K f x| ≤ 1 + ∑ x, ∑ y, |K x y| := by
  refine (abs_sub _ _).trans (add_le_add (hf x) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (Finset.single_le_sum
    (f := fun x => ∑ y, |K x y|) (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _)
      (Finset.mem_univ x))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf y)

theorem joint_prediction_le (hC : 0 < C) (hD : Dominated β (fun t : Spin N => t.val b) C)
    (hψ : Continuous ψ) (hs : 0 ≤ s) (hz : ∀ i, Continuous (z i)) (hz1 : ∀ i σ, |z i σ| ≤ 1)
    (hB : 0 < B) (hK : ∀ w : DyadicTorus k → ℝ, ∃ g : DyadicTorus k × Fin 3 → ℝ,
      (∀ f, ∑ x, w x * gap K f x = across g f) ∧ ∑ e, g e ^ 2 ≤ B * ∑ x, w x ^ 2) :
    joint (common β ψ k) z s (fun p => ∑ x,
      gap K (fun y => mean (lift (common β ψ k) z s p.1) (site b y)) x ^ 2) ≤
        12 * C * B * s * Fintype.card J := by
  let H := common β ψ k
  have hH : Continuous H := continuous_common hψ
  let u (g : J → ℝ) (x : DyadicTorus k) : ℝ := gap K (fun y => mean (lift H z s g) (site b y)) x
  let r : ℝ := (2 * C * B)⁻¹
  have hCB : 0 < 2 * C * B := by positivity
  have hr : 0 < r := inv_pos.mpr hCB
  have hr1 : r * (2 * C * B) = 1 := inv_mul_cancel₀ hCB.ne'
  let M : ℝ := 1 + ∑ x, ∑ y, |K x y|
  have hM : 0 ≤ M := add_nonneg zero_le_one
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _)
  let v (σ : Vertex (DyadicTorus k) → Spin N) (x : DyadicTorus k) : ℝ :=
    gap K (fun y => site b y σ) x
  let Φ (p : (J → ℝ) × (Vertex (DyadicTorus k) → Spin N)) : ℝ :=
    ∑ x, r * u p.1 x * v p.2 x - C * B * r ^ 2 * ∑ x, u p.1 x ^ 2
  have hsm (y : DyadicTorus k) : Tame fun p : (J → ℝ) × (Vertex (DyadicTorus k) → Spin N) =>
      mean (lift H z s p.1) (site b y) :=
    tame_mean (F := fun p => site b y p.2) hH hz (tame_spin (continuous_site b y))
  have hu (x : DyadicTorus k) :
      Tame fun p : (J → ℝ) × (Vertex (DyadicTorus k) → Spin N) => u p.1 x :=
    (hsm x).sub (tame_sum _ fun y _ => (hsm y).const_mul _)
  have hv (x : DyadicTorus k) : Continuous fun σ => v σ x := continuous_gap K (continuous_site b) x
  have hu1 (g : J → ℝ) (x : DyadicTorus k) : |u g x| ≤ M := abs_gap_le K
    (fun y => abs_mean_le (continuous_lift hH hz g) (continuous_site b y) (abs_site_le b y)) x
  have hv1 (σ) (x : DyadicTorus k) : |v σ x| ≤ M := abs_gap_le K (fun y => abs_site_le b y σ) x
  have hu2 : Tame fun p : (J → ℝ) × (Vertex (DyadicTorus k) → Spin N) => ∑ x, u p.1 x ^ 2 := by
    simp only [sq]
    exact tame_sum _ fun x _ => (hu x).mul (hu x)
  have hΦ : Tame Φ := (tame_sum _ fun x _ => ((hu x).const_mul r).mul (tame_spin (hv x))).sub
    (hu2.const_mul _)
  have hA (p) : |Φ p| ≤ (∑ _x : DyadicTorus k, r * M * M) +
      C * B * r ^ 2 * ∑ _x : DyadicTorus k, M ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_pos hr]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu1 _ x) hr.le) (hv1 _ x) (abs_nonneg _)
        (mul_nonneg hr.le hM)
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu1 _ x) 2
  have he := joint_entropy (s := s) hH hz hs hz1 hΦ.1 hA fun g => by
    obtain ⟨q, hq, hq2⟩ := hK fun x => r * u g x
    have h1 := integral_exp_slope_le (k := k) hD (continuous_value b) hψ q
    have h2 (σ) : Real.exp (Φ (g, σ)) * Real.exp (H σ) =
        Real.exp (-(C * B * r ^ 2 * ∑ x, u g x ^ 2)) *
          (Real.exp (slope (fun t : Spin N => t.val b) q fun x => σ (.inl x)) *
            Real.exp (common β ψ k σ)) := by
      rw [slope_eq, ← hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine congrArg Real.exp ?_
      dsimp only [Φ, v, H]
      ring
    simp only [h2]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_left (LeeYang.partition_pos hH).le (Real.exp_le_one_iff.mpr ?_)
    have h3 := mul_le_mul_of_nonneg_left hq2 hC.le
    simp only [mul_pow, ← Finset.mul_sum] at h3
    linarith
  have ht (g : J → ℝ) : mean (lift H z s g) (fun σ => Φ (g, σ)) =
      (4 * C * B)⁻¹ * ∑ x, u g x ^ 2 := by
    have hl := continuous_lift (s := s) hH hz g
    have h1 : mean (lift H z s g) (fun σ => ∑ x, r * u g x * v σ x) = r * ∑ x, u g x ^ 2 := by
      rw [mean_combination hl Finset.univ (fun x => r * u g x) hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show mean (lift H z s g) (fun σ => v σ x) = u g x from
        mean_gap hl K (continuous_site b) x]
      ring
    have h2 := mean_sub (lift H z s g) (F := fun σ => ∑ x, r * u g x * v σ x)
      (G := fun _ => C * B * r ^ 2 * ∑ x, u g x ^ 2)
      (continuous_finsetSum _ fun x _ => (hv x).const_mul _) continuous_const hl
    refine h2.trans ?_
    rw [h1, mean_const hl]
    dsimp only [r]
    field_simp
    ring
  rw [← joint_tower hH hz hΦ] at he
  simp only [ht] at he
  rw [joint_const_mul, inv_mul_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
