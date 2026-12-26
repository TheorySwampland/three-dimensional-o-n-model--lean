module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.ApproximationLine
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.ApproximationSmooth
import Mathlib.Tactic.Linarith

/-! Uniform approximation of a convex displacement cost on a compact set. We use a
finite smooth maximum of affine minorants, then divide by a constant to normalize
the curvature. Multiplying a cost by a positive constant preserves its minimizers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation

open Set

variable {c : ℝ → ℝ} {K : Set ℝ} {ε : ℝ}

private theorem bounds {I : Type} [Fintype I] [Nonempty I] {R : ℝ} (hR : 0 < R)
    (he : Real.log (Fintype.card I) ≤ R * ε) (a b : I → ℝ) (x : ℝ)
    (hu : ∀ i, a i * x + b i ≤ c x) (hl : ∃ i, c x - ε ≤ a i * x + b i) :
    |soft (fun i => R * a i) (fun i => R * b i) x / R - c x| ≤ ε := by
  have hp := total_pos (fun i => R * a i) (fun i => R * b i) x
  unfold soft
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hR, Real.log_le_iff_le_exp hp]
    have hi (i : I) : R * a i * x + R * b i ≤ R * c x := by
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hu i) hR.le
    calc
      _ ≤ ∑ _i : I, Real.exp (R * c x) :=
        Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (hi i)
      _ = Real.exp (Real.log (Fintype.card I) + R * c x) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add,
          Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · obtain ⟨i, hi⟩ := hl
    rw [sub_le_comm, le_div_iff₀ hR, Real.le_log_iff_exp_le hp]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      Real.exp (R * a i * x + R * b i)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
    apply Real.exp_le_exp.mpr
    rw [mul_comm _ R, mul_assoc R, ← mul_add]
    exact mul_le_mul_of_nonneg_left hi hR.le

private theorem scaled (hc : ConvexOn ℝ univ c) (hK : IsCompact K) (he : 0 < ε) :
    ∃ (g : ℝ → ℝ) (H R : ℝ), 0 < R ∧ Smooth g ∧
      (∀ x, |deriv g x| ≤ H ∧ deriv (deriv g) x ≤ H ^ 2) ∧ ∀ x ∈ K, |g x / R - c x| ≤ ε := by
  obtain ⟨I, hI, a, b, ⟨i, j, hij⟩, hu, hl⟩ := finite_lines hc hK he
  have : Nonempty I := ⟨i⟩
  let R := (Real.log (Fintype.card I) + 1) / ε
  have hn := Real.log_natCast_nonneg (Fintype.card I)
  have hr : 0 < R := div_pos (by linarith) he
  have hr' : Real.log (Fintype.card I) ≤ R * ε := by
    unfold R
    rw [div_mul_cancel₀ _ he.ne']
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨H, _, hH⟩ := soft_bounds (fun i => R * a i) (fun i => R * b i)
  refine ⟨_, H, R, hr, soft_smooth (fun i => R * a i) (fun i => R * b i)
    ⟨i, j, fun h => hij (mul_left_cancel₀ hr.ne' h)⟩, hH, ?_⟩
  exact fun x hx => bounds hr hr' a b x (fun i => hu i x hx) (hl x hx)

/-- A smooth approximant with globally bounded slope and strictly positive
curvature at most one, up to a positive cost multiplier. -/
theorem exists_smooth (hc : ConvexOn ℝ univ c) (hK : IsCompact K) (he : 0 < ε) :
    ∃ (f : ℝ → ℝ) (H s : ℝ), 0 < s ∧ Smooth f ∧ (∀ x, deriv (deriv f) x ≤ 1) ∧
      (∀ x, |deriv f x| ≤ H) ∧ ∀ x ∈ K, |s * f x - c x| ≤ ε := by
  obtain ⟨g, H, R, hR, hg, hb, hclose⟩ := scaled hc hK he
  let D := H ^ 2 + 1
  have hd : 0 < D := by unfold D; positivity
  let f (x : ℝ) := g x / D
  have hf : deriv f = fun x => deriv g x / D := funext fun _ => deriv_div_const D
  have hf' (x : ℝ) : deriv (deriv f) x = deriv (deriv g) x / D := by
    rw [hf, deriv_div_const]
  refine ⟨f, H / D, D / R, div_pos hd hR,
    ⟨hg.contDiff.div_const _, fun x => (hf' x).symm ▸ div_pos (hg.pos x) hd⟩, ?_, ?_, ?_⟩
  · intro x
    rw [hf', div_le_one hd]
    exact (hb x).2.trans (le_add_of_nonneg_right zero_le_one)
  · intro x
    rw [hf, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (hb x).1 hd.le
  · intro x hx
    rw [show D / R * f x = g x / R by unfold f; field_simp]
    exact hclose x hx

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation
end
