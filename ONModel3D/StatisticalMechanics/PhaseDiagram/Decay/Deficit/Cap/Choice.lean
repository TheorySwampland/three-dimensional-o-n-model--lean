module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Price

/-! The scales can be fixed as powers of the order. Hence the cap holds with an
arbitrary prescribed polynomial tail for each individual test of a screened family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Filter


namespace Trial

variable {r t : ℕ} {b c c' err : ℝ}

theorem scale_of_bounds (hr : 1 ≤ r) (hb : 0 ≤ b)
    (h : 100000 ≤ (r:ℝ)^t) (h₁ : (r:ℝ) ≤ (r:ℝ)^t) (h₂ : b ≤ (r:ℝ)^t)
    (hc : c ≤ (r:ℝ)^t) (hc' : c' ≤ (r:ℝ)^t) (he : ((r:ℝ)^t)⁻¹ ≤ err)
    (hpay : ∀ v : ℝ, (r:ℝ)^(-0.03:ℝ) ≤ v →
      8 * normalize r v * (((r:ℝ)^t)^500*2*pieceSize r (2^r*((r:ℝ)^t)^25)) ≤ target r) :
    Nonempty (Scale r b c c' err) := by
  let B := (r:ℝ)^t
  let V := B^25
  have hB : 100000 ≤ B := h
  have hB' : 512 ≤ B := by linarith
  have h₀ : 1 ≤ B := by linarith
  have h₃ : B ≤ V := le_self_pow₀ h₀ (by decide)
  have hv : 1 ≤ V := h₀.trans h₃
  have hpos := zero_lt_one.trans_le hv
  have hp := zero_lt_one.trans_le h₀
  have hn : (((r^t)^500:ℕ):ℝ) = V^20 := by
    unfold V B
    push_cast
    rw [← pow_mul ((r:ℝ)^t) 25 20]
  have hδ := pow_le_one₀ (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ hv) (n := 8)
  have hm : V ≤ 2^r * V := le_mul_of_one_le_left hpos.le (one_le_pow₀ one_le_two)
  refine ⟨⟨B^4,V⁻¹^8,V⁻¹,2^r*V,(r^t)^500,B⁻¹,V⁻¹,B⁻¹^2,hr,one_le_pow₀ h₀,by positivity,
    hδ,by positivity,hv.trans hm,by positivity,by positivity,?_,?_,hc'.trans (h₃.trans hm),
    shift_le h h₁ hr,increment_le hB' hc,?_,?_,?_⟩⟩
  · calc
      8*b ≤ B*B := mul_le_mul (by linarith) h₂ hb hp.le
      _ ≤ B^4*B⁻¹ := by
        rw [show B^4*B⁻¹ = B^3 by field_simp,← sq]
        exact pow_le_pow_right₀ h₀ (by decide)
  · have h₅ := increment_le hB' h₀
    rw [one_mul] at h₅
    exact h₅.trans (mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hv))
  · rw [hn]
    exact count_le hB' h₁ hb h₂
  · rw [hn]
    exact (chance_le hB' h₁ h₃).trans he
  · intro v hv'
    push_cast
    exact hpay v hv'

theorem scale_exists (d p c c' : ℝ) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Scale r ((r:ℝ)^d) c c' ((r:ℝ)^(-p))) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 1 (max d p))
  have ht₁ : 1 ≤ (t:ℝ) := (le_max_left _ _).trans ht.le
  have hd : d ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht.le)
  have hp : p ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht.le)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 1,hn.eventually (eventually_ge_atTop (100000:ℝ)),
    hn.eventually (eventually_ge_atTop c),hn.eventually (eventually_ge_atTop c'),pay_eventually t]
    with r hr h hc hc' hpay
  have h₀ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ : (r:ℝ) ≤ (r:ℝ)^t := le_self_pow₀ h₀ (by
    have : 1 ≤ t := by exact_mod_cast ht₁
    omega)
  refine scale_of_bounds hr (by positivity) (h.trans h₁) h₁ ?_ (hc.trans h₁)
    (hc'.trans h₁) ?_ hpay
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₀ hd
  rw [← Real.rpow_natCast,Real.rpow_neg r.cast_nonneg]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le h₀ hp)

theorem cap_order (d p : ℝ) : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ {N : ℕ+} {S : Finset Site}
    {K : ℕ} (T : Trial N S K r), T.Moment ((r:ℝ)^d) → ∀ v : ℝ, (r:ℝ)^(-0.03:ℝ) ≤ v →
    Usually T.tree (fun ξ => (∀ k, T.start ≤ k → k ≤ T.stop → T.BoundAt k ξ) →
      T.Success ξ v) ((r:ℝ)^(-p)) := by
  obtain ⟨c,_,hc⟩ := maximal_exists
  obtain ⟨c',hc₀,hc'⟩ := projection_exists
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 (scale_exists d p c c')
  refine ⟨r₀,?_⟩
  intro r hr N S K T h v hv
  obtain ⟨sc⟩ := hr₀ r hr
  exact T.one (by positivity) hc hc' hc₀ h sc hv

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
