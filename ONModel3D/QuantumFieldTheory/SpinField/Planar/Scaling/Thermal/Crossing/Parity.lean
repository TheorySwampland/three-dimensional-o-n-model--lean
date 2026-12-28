module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Four
import Mathlib.Tactic.FinCases

/-! Exchanging the two inner positions detects the spin parity of each
spectral measure. Equality in the resulting integral bound gives the
support assertion without assuming a discrete spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction QFTInfra.Foundation Filter MeasureTheory
open Mobius Spectrum
open scoped Topology

/-- Ordinary four-point expansion throughout the punctured radial disk. -/
structure Resolution (P : Stress.Four) (Δ : ℝ) (μ : Spectrum) : Prop where
  integrable : ∀ ξ, Interior ξ → ∀ g, Integrable (partialWave ξ) (μ g)
  alternate : ∀ ξ, Interior ξ →
    pattern P Δ alternating ξ = value μ ξ .singlet + value μ ξ .odd
  reverse : ∀ ξ, Interior ξ →
    pattern P Δ reversed ξ = value μ ξ .singlet - value μ ξ .odd
  equal : ∀ ξ, Interior ξ → pattern P Δ pairedCharge ξ = value μ ξ .charged

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}
  {P : Stress.Four} {Δ : ℝ} {μ : Spectrum} {ξ : ℂ} {r : ℝ}

theorem Resolution.expansion (h : Resolution P Δ μ) : Expansion P Δ μ := by
  have hn : 0 < ‖((Crossing.radius 0 : ℝ) : ℂ)‖ ∧ ‖((Crossing.radius 0 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_mem 0).1]
    exact radius_mem 0
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn.1),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hn.2)] with z hz hw
  have hi : Interior z := ⟨norm_pos_iff.mp hz, hw⟩
  exact ⟨h.integrable z hi, h.alternate z hi, h.reverse z hi, h.equal z hi⟩

theorem interior_real (hr : 0 < r) (hr' : r < 1) : Interior (r : ℂ) :=
  ⟨Complex.ofReal_ne_zero.mpr hr.ne', by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact hr'⟩

theorem partialWave_real (hr : 0 < r) (x : ℝ × ℕ) :
    partialWave r x = r ^ x.1 := by
  simp only [partialWave, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.arg_ofReal_of_nonneg hr.le, zonal_zero, mul_one]

theorem partialWave_neg (hr : 0 < r) (x : ℝ × ℕ) :
    partialWave (-(r : ℂ)) x = (-1) ^ x.2 * r ^ x.1 := by
  have hz : zonal x.2 Real.pi = (-1) ^ x.2 := by
    have hs := Polynomial.shiftedLegendre_eval_symm x.2 (1 : ℝ)
    have ht := zonal_zero x.2
    norm_num [zonal] at ht ⊢
    simpa only [sub_self, ht, mul_one] using hs
  rw [partialWave, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith), hz, mul_comm]

private def innerSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private theorem inner_frame (ξ : ℂ) : frame (-ξ) = frame ξ ∘ innerSwap := by
  funext i
  fin_cases i <;> simp [frame, innerSwap, Equiv.swap_apply_def]

private theorem inner_pattern (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hi : Interior ξ) (Δ : ℝ) (s : Fin 4 → ℝ) :
    pattern (K 4) Δ (s ∘ innerSwap) (-ξ) = pattern (K 4) Δ s ξ := by
  erw [pattern, pattern, norm_neg, inner_frame]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr innerSwap.symm (Equiv.refl (Fin 2))) _ _ fun l => ?_
  change _ = polarization (s ∘ innerSwap) (l ∘ innerSwap) *
    K 4 (l ∘ innerSwap) ((point ∘ frame ξ) ∘ innerSwap)
  rw [polarization_permute, permute_four hm hk innerSwap _ _
    (point_injective.comp hi.frame_injective)]

theorem Resolution.reflect (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hi : Interior ξ) (g : Sector) :
    (-1) ^ g.parity * value μ (-ξ) g = value μ ξ g := by
  have hn : Interior (-ξ) := ⟨neg_ne_zero.mpr hi.1, by rw [norm_neg]; exact hi.2⟩
  have ha := inner_pattern hm hk hi Δ alternating
  have hb := inner_pattern hm hk hi Δ reversed
  have ht := inner_pattern hm hk hi Δ pairedCharge
  have he : alternating ∘ innerSwap = -reversed := by
    funext i
    fin_cases i <;> simp [alternating, reversed, innerSwap, Equiv.swap_apply_def]
  have hf : reversed ∘ innerSwap = -alternating := by
    funext i
    fin_cases i <;> simp [alternating, reversed, innerSwap, Equiv.swap_apply_def]
  have hg : pairedCharge ∘ innerSwap = pairedCharge := by
    funext i
    fin_cases i <;> rfl
  erw [he, pattern_neg, h.reverse _ hn, h.alternate _ hi] at ha
  erw [hf, pattern_neg, h.alternate _ hn, h.reverse _ hi] at hb
  erw [hg, h.equal _ hn, h.equal _ hi] at ht
  cases g <;> norm_num [Sector.parity] <;> linarith

private theorem signed (g : Sector) (l : ℕ) :
    (-1 : ℝ) ^ g.parity * (-1) ^ l = if l % 2 = g.parity then 1 else -1 := by
  rcases Nat.even_or_odd l with he | ho
  · rw [he.neg_one_pow, Nat.even_iff.mp he]
    cases g <;> norm_num [Sector.parity]
  · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]
    cases g <;> norm_num [Sector.parity]

/-- No positive mass is possible at the wrong spin parity, since it
would make the comparison with the reversed pair strict. -/
theorem Resolution.parity (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (g : Sector) :
    ∀ᵐ x ∂μ g, x.2 % 2 = g.parity := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hi := interior_real hr (by norm_num [r])
  have hn : Interior (-(r : ℂ)) := ⟨neg_ne_zero.mpr hi.1, by rw [norm_neg]; exact hi.2⟩
  let f := fun x => (-1 : ℝ) ^ g.parity * partialWave (-(r : ℂ)) x
  have he (x : ℝ × ℕ) :
      f x = (if x.2 % 2 = g.parity then 1 else -1) * r ^ x.1 := by
    unfold f
    rw [partialWave_neg hr, ← mul_assoc, signed]
  have hf : Integrable f (μ g) := (h.integrable _ hn g).const_mul _
  have hb : f ≤ᵐ[μ g] partialWave r := by
    filter_upwards with x
    rw [he, partialWave_real hr]
    split
    · rw [one_mul]
    · exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hr _).le (by norm_num)
  have hv : (-1 : ℝ) ^ g.parity * (if g = .singlet then (1 : ℝ) else 0) =
      (if g = .singlet then 1 else 0) := by cases g <;> norm_num [Sector.parity]
  have hp := h.reflect hm hk hi g
  rw [value, value, mul_add, hv] at hp
  have hz : ∫ x, f x ∂μ g = ∫ x, partialWave r x ∂μ g := by
    unfold f
    rw [integral_const_mul]
    exact add_left_cancel hp
  filter_upwards [(integral_eq_iff_of_ae_le hf (h.integrable _ hi g) hb).mp hz] with x hx
  rw [he, partialWave_real hr] at hx
  by_contra hne
  rw [ite_eq_right hne, neg_one_mul] at hx
  exact (Real.rpow_pos_of_pos hr x.1).ne' (neg_eq_self.mp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
