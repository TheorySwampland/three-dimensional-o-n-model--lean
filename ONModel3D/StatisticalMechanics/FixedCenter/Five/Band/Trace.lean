module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Resolvent
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Dispersion

/-! Compute the trace of the squared Green operator using its columns and Parseval.
Only the constant-amplitude input from a single point needs to be transformed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter PhaseDiagram Infrared StatMech.FrontierA
open scoped InnerProductSpace

variable {k : ℕ} {m : ℝ} {S : Space k →ₗ[ℝ] Space k}

private theorem fourier_massive (m : ℝ) (v : Space k) (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (massive m v).ofLp χ =
      ((m + isingTorusCharacterDispersion χ : ℝ) : ℂ) * finiteTorusFourierCoeff v.ofLp χ := by
  rw [Complex.ofReal_add, add_mul, ← fourier_torusLaplace]
  change finiteTorusFourierCoeff (m • v.ofLp + torusLaplace v.ofLp) χ = _
  simp only [finiteTorusFourierCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

private theorem column_mode (hm : 0 < m) (hs : ∀ v, massive m (S v) = v)
    (i : DyadicTorus k) (χ : Periodic.Frequency k) :
    Complex.normSq (finiteTorusFourierCoeff (S (EuclideanSpace.single i 1)).ofLp χ) =
      1 / (m + isingTorusCharacterDispersion χ) ^ 2 := by
  have hn : 0 ≤ isingTorusCharacterDispersion χ :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc : finiteTorusFourierCoeff (Pi.single i 1) χ = χ i := by
    rw [finiteTorusFourierCoeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have e := fourier_massive m (S (EuclideanSpace.single i 1)) χ
  rw [hs] at e
  have he := congrArg Complex.normSq e
  change Complex.normSq (finiteTorusFourierCoeff (Pi.single i 1) χ) = _ at he
  rw [hc, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, AddChar.norm_apply,
    one_pow, ← sq] at he
  rw [eq_div_iff (by positivity), mul_comm]
  exact he.symm

theorem trace_square (hm : 0 < m) (hS : S.IsSymmetric) (hs : ∀ v, massive m (S v) = v) :
    LinearMap.trace ℝ (Space k) (S ∘ₗ S) =
      ∑ χ : Periodic.Frequency k, 1 / (m + isingTorusCharacterDispersion χ) ^ 2 := by
  let A := ∑ χ : Periodic.Frequency k, 1 / (m + isingTorusCharacterDispersion χ) ^ 2
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : V ≠ 0 := by unfold V; positivity
  have hc (i : DyadicTorus k) :
      ⟪EuclideanSpace.single i 1, (S ∘ₗ S) (EuclideanSpace.single i 1)⟫_ℝ = A / V := by
    rw [LinearMap.comp_apply, ← hS, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq,
      eq_div_iff hV, mul_comm]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show V = (Fintype.card (DyadicTorus k) : ℝ) from rfl, ← Periodic.parseval]
    exact Finset.sum_congr rfl fun χ _ => column_mode hm hs i χ
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℝ)]
  simp only [EuclideanSpace.basisFun_apply, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ A hV

theorem eventual_trace_square {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop,
    ∀ S : Space k →ₗ[ℝ] Space k, S.IsSymmetric → (∀ v, massive (ρ ^ 2) (S v) = v) →
      LinearMap.trace ℝ (Space k) (S ∘ₗ S) ≤ 109 * Fintype.card (DyadicTorus k) / ρ := by
  filter_upwards [dispersion_bound hρ] with k hk S hS hs
  exact (trace_square (sq_pos_of_pos hρ) hS hs).trans_le hk

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
