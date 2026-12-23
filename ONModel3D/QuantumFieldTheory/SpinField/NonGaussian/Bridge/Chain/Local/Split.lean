module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Field

/-! The form of one mark bounds a pair of different marks by products of one arm and one crossed mark. The bound is linear in each mark and passes to points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

/-- A product which grows linearly along all positive combinations is bounded by the mixed terms. -/
theorem split_real {A m₁ m₂ n₁ n₂ S : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ n₁) (h₄ : 0 ≤ n₂)
    (h : ∀ u : ℝ, 0 < u → A*u*S ≤ (m₁+u*m₂)*(n₁+u*n₂)) : A*S ≤ 2*(m₁*n₂+m₂*n₁) := by
  by_contra! hn
  have hB : 0 ≤ m₁*n₂+m₂*n₁ := add_nonneg (mul_nonneg h₁ h₄) (mul_nonneg h₂ h₃)
  set d := A*S-(m₁*n₂+m₂*n₁) with hd
  have hd' : m₁*n₂+m₂*n₁ < d := by linarith only [hn,hd]
  have hp : 0 < d := hB.trans_lt hd'
  have hq (u : ℝ) (hu : 0 < u) : u*d ≤ m₁*n₁+u^2*(m₂*n₂) := by
    have := h u hu
    linarith only [this,hd,show u*d = A*u*S-u*(m₁*n₂+m₂*n₁) by rw [hd]; ring,
      show (m₁+u*m₂)*(n₁+u*n₂) = m₁*n₁+u*(m₁*n₂+m₂*n₁)+u^2*(m₂*n₂) by ring]
  rcases (mul_nonneg h₂ h₄).eq_or_lt with hz | hz
  · have := hq ((m₁*n₁+1)/d) (div_pos (by linarith only [mul_nonneg h₁ h₃]) hp)
    rw [div_mul_cancel₀ _ hp.ne',← hz,mul_zero,add_zero] at this
    linarith only [this]
  · have := hq (d/(2*(m₂*n₂))) (by positivity)
    have he : d/(2*(m₂*n₂))*d = 2*(d^2/(4*(m₂*n₂))) := by field_simp; ring
    have he' : (d/(2*(m₂*n₂)))^2*(m₂*n₂) = d^2/(4*(m₂*n₂)) := by field_simp; ring
    rw [he,he'] at this
    have h₅ : d^2/(4*(m₂*n₂)) ≤ m₁*n₁ := by linarith only [this]
    rw [div_le_iff₀ (by positivity)] at h₅
    have h₆ := mul_self_lt_mul_self hB hd'
    linarith only [h₅,h₆,sq_nonneg (m₁*n₂-m₂*n₁),
      show (m₁*n₂-m₂*n₁)^2 = (m₁*n₂+m₂*n₁)*(m₁*n₂+m₂*n₁)-4*(m₁*n₁*(m₂*n₂)) by ring]

/-- A continuous mark of mass one near a given point. -/
theorem exists_bump (y : Point 2) {δ : ℝ} (hδ : 0 < δ) : ∃ φ : Point 2 → ℝ, Continuous φ ∧ 0 ≤ φ ∧
    (∀ u, φ u ≠ 0 → ‖u-y‖ < δ) ∧ ∫⁻ u, ENNReal.ofReal (φ u) = 1 := by
  let f : Point 2 → ℝ := fun u => max 0 (δ-‖u-y‖)
  have hc : Continuous f := continuous_const.max (continuous_const.sub
    (continuous_id.sub continuous_const).norm)
  have hn : 0 ≤ f := fun u => le_max_left ..
  have hs (u) (hu : f u ≠ 0) : ‖u-y‖ < δ := by
    by_contra! hh
    exact hu (max_eq_left (by linarith only [hh]))
  have hk : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y δ) fun u hu => by
    by_contra h
    exact hu (mem_closedBall_iff_norm.mpr (hs u h).le)
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hk
  have hp : 0 < ∫ u, f u := hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hn (x := y) (by
    simp only [f,sub_self,norm_zero,sub_zero]
    exact (lt_max_of_lt_right hδ).ne')
  refine ⟨fun u => (∫ u, f u)⁻¹ * f u,continuous_const.mul hc,
    fun u => mul_nonneg (inv_nonneg.mpr hp.le) (hn u),fun u hu => hs u (right_ne_zero_of_mul hu),?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (.of_forall fun u => mul_nonneg (inv_nonneg.mpr hp.le) (hn u)),integral_const_mul,
    inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

variable {F : Field} {t : ℝ} {ψ χ a b : Point 2 → ℝ} {x y z : Point 2}

/-- The product bound for two marks at one site. -/
theorem Law.split (h : Law F t) (hb : Leg t b) (hx : ‖x‖ < t) (hψ : Mark t x ψ) (hχ : Mark t x χ) :
    F.A b x*(double ψ χ (F.s b b x)).toReal ≤
      2*((mass ψ (F.w b x)).toReal*(mass χ (F.n b b x)).toReal +
        (mass χ (F.w b x)).toReal*(mass ψ (F.n b b x)).toReal) := by
  have hm₁ : Measurable (F.w b x) :=
    (h.measurable_w b hb).comp (measurable_const (a := x) |>.prodMk measurable_id)
  have hm₂ : Measurable (F.n b b x) :=
    (h.measurable_n b b hb hb).comp (measurable_const (a := x) |>.prodMk measurable_id)
  have hm₃ : Measurable fun p : Point 2 × Point 2 => F.s b b x p.1 p.2 :=
    (h.measurable_s b b hb hb).comp (measurable_const (a := x) |>.prodMk measurable_id)
  have hA := (h.linear_A x).nonneg b hb
  have hJ := (h.linear_J b x hb).nonneg b hb
  refine split_real ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg fun u hu => ?_
  obtain ⟨_,_,h₃,hf⟩ := h.form b b x (ψ+u • χ) hb hb hx (hψ.add (hχ.smul hu.le))
  obtain ⟨h₄,h₅,_⟩ := h.form b b x ψ hb hb hx hψ
  obtain ⟨h₆,h₇,_⟩ := h.form b b x χ hb hb hx hχ
  have hn := smul_nonneg hu.le hχ.nonneg
  have hs {f : Point 2 → ℝ} (hf : Measurable f) (h₁ : mass ψ f ≠ ⊤) (h₂ : mass χ f ≠ ⊤) :
      (mass (ψ+u • χ) f).toReal = (mass ψ f).toReal + u*(mass χ f).toReal := by
    rw [mass_window hψ.nonneg hn hψ.continuous hf,mass_scale hu.le,
      ENNReal.toReal_add h₁ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hu.le]
  rw [hs hm₁ h₄ h₆,hs hm₂ h₅ h₇] at hf
  have hd : ENNReal.ofReal (2*u)*double ψ χ (F.s b b x) ≤ double (ψ+u • χ) (ψ+u • χ) (F.s b b x) := by
    have hw : ψ+u • χ = ∑ k : Bool, (cond k 1 u : ℝ) • (cond k ψ χ : Point 2 → ℝ) := by
      simp only [Fintype.sum_bool,Bool.cond_true,Bool.cond_false,one_smul]
    have he := double_sum Finset.univ (ψ := fun k : Bool => cond k ψ χ) (u := fun k => cond k 1 u)
      (fun k => by cases k <;> simp [hu.le]) (fun k => by cases k; exacts [hχ.nonneg,hψ.nonneg])
      (fun k => by cases k; exacts [hχ.continuous,hψ.continuous]) (H := F.s b b x) hm₃
    have hs₁ : double χ ψ (F.s b b x) = double ψ χ (F.s b b x) := by
      rw [double_swap hχ.continuous hψ.continuous hm₃]
      exact congrArg _ (funext₂ fun y z => h.symm_s b b x z y)
    rw [hw,he]
    simp only [Fintype.sum_bool,Bool.cond_true,Bool.cond_false,one_mul,mul_one,hs₁]
    rw [two_mul,ENNReal.ofReal_add hu.le hu.le,add_mul,add_assoc]
    refine le_add_of_nonneg_of_le zero_le ?_
    rw [← add_assoc]
    exact le_add_of_nonneg_right zero_le
  have hd' := ENNReal.toReal_mono h₃ hd
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hd'
  rcases hA.eq_or_lt with hz | hA
  · rw [← hz,zero_mul,zero_mul]
    positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hA)
  have h₈ := mul_le_mul_of_nonneg_left hd' (sq_nonneg (F.A b x))
  have h₉ := mul_nonneg hJ (sq_nonneg ((mass ψ (F.w b x)).toReal+u*(mass χ (F.w b x)).toReal))
  linarith only [hf,h₈,h₉]

theorem mass_upper {f : Point 2 → ℝ} {K : ℝ} (h : ∀ y, ψ y ≠ 0 → f y ≤ K) :
    mass ψ f ≤ (∫⁻ y, ENNReal.ofReal (ψ y)) * ENNReal.ofReal K := by
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mass_mono (g := fun _ => K) fun y hy => ⟨le_rfl,h y hy⟩

theorem mass_lower {f : Point 2 → ℝ} {K : ℝ} (h : ∀ y, ψ y ≠ 0 → K ≤ f y) :
    (∫⁻ y, ENNReal.ofReal (ψ y)) * ENNReal.ofReal K ≤ mass ψ f := by
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mass_mono (f := fun _ => K) fun y hy => ⟨le_rfl,h y hy⟩

/-- The product bound for two marks at points. -/
theorem Law.point (h : Law F t) (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    F.A b x*F.s b b x y z ≤ 2*(F.w b x y*F.n b b x z + F.w b x z*F.n b b x y) := by
  have hA := (h.linear_A x).nonneg b hb
  have near {f : Point 2 → ℝ} {p : Point 2} (hp : ‖p‖ < t) (hxp : x ≠ p)
      (hf : ContinuousOn f {q | ‖q‖ < t ∧ x ≠ q}) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in 𝓝 p, |f q - f p| < ε := by
    have ho : IsOpen {q : Point 2 | ‖q‖ < t ∧ x ≠ q} :=
      (isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun continuous_const continuous_id)
    exact Metric.tendsto_nhds.mp (hf.continuousAt (ho.mem_nhds ⟨hp,hxp⟩)) ε hε
  have hw : ContinuousOn (F.w b x) {q | ‖q‖ < t ∧ x ≠ q} := (h.continuous_w b hb).comp
    (by fun_prop : Continuous fun q : Point 2 => (x,q)).continuousOn fun q hq => ⟨hx,hq⟩
  have hn : ContinuousOn (F.n b b x) {q | ‖q‖ < t ∧ x ≠ q} := (h.continuous_n b b hb hb).comp
    (by fun_prop : Continuous fun q : Point 2 => (x,q)).continuousOn fun q hq => ⟨hx,hq⟩
  have hs : ContinuousAt (fun p : Point 2 × Point 2 => F.s b b x p.1 p.2) (y,z) := by
    have ho : IsOpen {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ x ≠ p.1 ∧ x ≠ p.2 ∧ p.1 ≠ p.2} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt continuous_snd.norm continuous_const).inter
          ((isOpen_ne_fun continuous_const continuous_fst).inter
            ((isOpen_ne_fun continuous_const continuous_snd).inter
              (isOpen_ne_fun continuous_fst continuous_snd))))
    exact ((h.continuous_s b b hb hb).comp (by fun_prop : Continuous fun p : Point 2 × Point 2 =>
      (x,p.1,p.2)).continuousOn fun p hp => ⟨hx,hp⟩).continuousAt (ho.mem_nhds ⟨hy,hz,hxy,hxz,hyz⟩)
  have key (ε : ℝ) (hε : 0 < ε) : F.A b x*(F.s b b x y z-ε) ≤
      2*((F.w b x y+ε)*(F.n b b x z+ε) + (F.w b x z+ε)*(F.n b b x y+ε)) := by
    have hs' := Metric.tendsto_nhds.mp hs ε hε
    rw [nhds_prod_eq,eventually_prod_iff] at hs'
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := hs'
    have place {p : Point 2} (hp : ‖p‖ < t) (hxp : x ≠ p) {R : Point 2 → Prop} (hR : ∀ᶠ q in 𝓝 p, R q) :
        ∃ φ, Mark t x φ ∧ (∀ q, φ q ≠ 0 → R q ∧ F.w b x q ≤ F.w b x p+ε ∧ F.n b b x q ≤ F.n b b x p+ε) ∧
          ∫⁻ u, ENNReal.ofReal (φ u) = 1 := by
      obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ((hR.and (near hp hxp hw ε hε)).and
        (near hp hxp hn ε hε))
      let ρ := min (δ) (min ((t-‖p‖)/2) (‖p-x‖/2))
      have hρ : 0 < ρ := lt_min hδ (lt_min (half_pos (sub_pos.mpr hp))
        (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp.symm))))
      obtain ⟨φ,h₁,h₂,h₃,h₄⟩ := exists_bump p hρ
      refine ⟨φ,⟨h₁,h₂,⟨‖p‖+(t-‖p‖)/2,by linarith only [hp],fun q hq => ?_⟩,⟨‖p-x‖/2,half_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxp.symm)),fun q hq => ?_⟩⟩,fun q hq => ?_,h₄⟩
      · have h₅ := (h₃ q hq).trans_le ((min_le_right ..).trans (min_le_left ..))
        linarith only [norm_le_norm_add_norm_sub' q p,h₅]
      · have h₅ := (h₃ q hq).trans_le ((min_le_right ..).trans (min_le_right ..))
        have h₆ := norm_sub_le_norm_sub_add_norm_sub p q x
        rw [norm_sub_rev p q] at h₆
        linarith only [h₅,h₆]
      · obtain ⟨⟨k₁,k₂⟩,k₃⟩ := hh (dist_eq_norm q p ▸ (h₃ q hq).trans_le (min_le_left ..))
        exact ⟨k₁,by linarith only [(abs_lt.mp k₂).2],by linarith only [(abs_lt.mp k₃).2]⟩
    obtain ⟨φ,h₁,h₂,h₃⟩ := place hy hxy hP
    obtain ⟨χ,h₄,h₅,h₆⟩ := place hz hxz hQ
    have hk := h.split hb hx h₁ h₄
    have hup {φ f : Point 2 → ℝ} {K : ℝ} (hφ : ∫⁻ u, ENNReal.ofReal (φ u) = 1)
        (hf : ∀ q, φ q ≠ 0 → f q ≤ K) (hK : 0 ≤ K) : (mass φ f).toReal ≤ K := by
      have := mass_upper hf
      rw [hφ,one_mul] at this
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans_eq (ENNReal.toReal_ofReal hK)
    have g₁ := (h.linear_w x y).nonneg b hb
    have g₂ := (h.linear_w x z).nonneg b hb
    have g₃ := (h.linear_n b x y hb).nonneg b hb
    have g₄ := (h.linear_n b x z hb).nonneg b hb
    have e₁ := hup h₃ (fun q hq => (h₂ q hq).2.1) (by positivity)
    have e₂ := hup h₃ (fun q hq => (h₂ q hq).2.2) (by positivity)
    have e₃ := hup h₆ (fun q hq => (h₅ q hq).2.1) (by positivity)
    have e₄ := hup h₆ (fun q hq => (h₅ q hq).2.2) (by positivity)
    have hd : ENNReal.ofReal (F.s b b x y z-ε) ≤ double φ χ (F.s b b x) := by
      calc _ = ∫⁻ q, ENNReal.ofReal (φ q)*ENNReal.ofReal (F.s b b x y z-ε) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,h₃,one_mul]
        _ ≤ _ := lintegral_mono fun q => by
          by_cases hq : φ q = 0
          · simp only [hq,ENNReal.ofReal_zero,zero_mul,zero_le]
          refine mul_le_mul_right ?_ _
          have := mass_lower (ψ := χ) (f := F.s b b x q) (K := F.s b b x y z-ε) fun r hr => by
            have := hPQ (h₂ q hq).1 (h₅ r hr).1
            rw [Real.dist_eq] at this
            linarith only [(abs_lt.mp this).1]
          rwa [h₆,one_mul] at this
    have hfin : double φ χ (F.s b b x) ≠ ⊤ := by
      have h₇ := (h.form b b x (φ+χ) hb hb hx (h₁.add h₄)).2.2.1
      refine ne_top_of_le_ne_top h₇ (double_mono fun y z _ _ => ⟨?_,?_,le_rfl⟩)
      · exact le_add_of_nonneg_right (h₄.nonneg y)
      · exact le_add_of_nonneg_left (h₁.nonneg z)
    have hd' := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hd
    refine (mul_le_mul_of_nonneg_left hd' hA).trans (hk.trans (mul_le_mul_of_nonneg_left
      (add_le_add ?_ ?_) zero_le_two))
    · exact mul_le_mul e₁ e₄ ENNReal.toReal_nonneg (by positivity)
    · exact mul_le_mul e₃ e₂ ENNReal.toReal_nonneg (by positivity)
  have hl : Tendsto (fun ε : ℝ => 2*((F.w b x y+ε)*(F.n b b x z+ε) + (F.w b x z+ε)*(F.n b b x y+ε)) -
      F.A b x*(F.s b b x y z-ε)) (𝓝[>] 0) (𝓝 (2*((F.w b x y+0)*(F.n b b x z+0) +
        (F.w b x z+0)*(F.n b b x y+0)) - F.A b x*(F.s b b x y z-0))) :=
    ((by fun_prop : Continuous fun ε : ℝ => 2*((F.w b x y+ε)*(F.n b b x z+ε) +
      (F.w b x z+ε)*(F.n b b x y+ε)) - F.A b x*(F.s b b x y z-ε)).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun ε hε => sub_nonneg.mpr (key ε hε))
  simpa only [add_zero,sub_zero,sub_nonneg] using this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
