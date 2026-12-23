module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Nest

/-! A return from a fixed shell to a vanishing one has vanishing mass, two marks in one shell on one side of the origin are bounded in the common unit, and the two legs at a pair of close marks may be exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

variable {F : Field} {t C D K P Q δ ε r : ℝ} {B a b : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {φ χ : Point 2 → ℝ}
  {x y z : Point 2}

theorem Mark.compact (hφ : Mark t x φ) : HasCompactSupport φ := by
  obtain ⟨r,_,h⟩ := hφ.inside
  exact HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun z hz => by
    by_contra hn
    exact hz (mem_closedBall_zero_iff.mpr (h z hn))

theorem Mark.total (hφ : Mark t x φ) : ∫⁻ y, ENNReal.ofReal (φ y) ≠ ⊤ :=
  (hφ.continuous.integrable_of_hasCompactSupport hφ.compact).lintegral_lt_top.ne

theorem Law.inverse_bound (h : Law F t) (hb : Leg t b) (hn : b ≠ 0) (hr : r < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Point 2, ‖y‖ ≤ r → (F.A b y)⁻¹ ≤ K := by
  have hc : ContinuousOn (fun y => (F.A b y)⁻¹) (Metric.closedBall 0 r) :=
    ((h.continuous_A b hb).mono fun y hy => (mem_closedBall_zero_iff.mp hy).trans_lt hr).inv₀
      fun y hy => (h.positive_A b y hb hn ((mem_closedBall_zero_iff.mp hy).trans_lt hr)).ne'
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Point 2) r).exists_bound_of_continuousOn hc
  exact ⟨max K 0,le_max_right ..,fun y hy => ((le_abs_self _).trans
    (hK y (mem_closedBall_zero_iff.mpr hy))).trans (le_max_left ..)⟩

theorem Law.point_div (h : Law F t) (hb : Leg t b) (hn : b ≠ 0) (hx : ‖x‖ < t) (hy : ‖y‖ < t)
    (hz : ‖z‖ < t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {K : ℝ} (hK : (F.A b x)⁻¹ ≤ K) :
    F.s b b x y z ≤ 2*K*(F.w b x y*F.n b b x z + F.w b x z*F.n b b x y) := by
  have hA := h.positive_A b x hb hn hx
  have hp := h.point hb hx hy hz hxy hxz hyz
  have hq : 0 ≤ F.w b x y*F.n b b x z + F.w b x z*F.n b b x y :=
    add_nonneg (mul_nonneg (h.w_nonneg hb ..) (h.n_nonneg hb ..))
      (mul_nonneg (h.w_nonneg hb ..) (h.n_nonneg hb ..))
  have h₁ := (le_div_iff₀' hA).mpr hp
  refine h₁.trans ?_
  rw [div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_left hK (mul_nonneg zero_le_two hq)
  linarith only [this]

/-- The return to a vanishing shell. -/
theorem Shell.back (hψ : Shell F t B C δ ψ) (h : Law F t) (hb : Leg t b) (hn : b ≠ 0) (l : ℕ) :
    Tendsto (fun k => double (ψ l) (ψ k) fun y z => F.s b b y 0 z) atTop (𝓝 0) := by
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact h.pos
  obtain ⟨r,hr,h₁⟩ := (hψ.mark l).inside
  obtain ⟨η,hη,h₂⟩ := (hψ.mark l).away
  simp only [sub_zero] at h₂
  obtain ⟨K,hK,hk⟩ := h.inverse_bound hb hn hr
  let S : Set (Point 2 × Point 2) := (Metric.closedBall 0 r ∩ {y | η ≤ ‖y‖}) ×ˢ
    Metric.closedBall 0 (min (η/2) (t/2))
  have hS : IsCompact S := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).prod (isCompact_closedBall _ _)
  have hin : S ⊆ {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} := fun p hp => by
    have k₁ := mem_closedBall_zero_iff.mp hp.1.1
    have k₂ : η ≤ ‖p.1‖ := hp.1.2
    have k₃ := mem_closedBall_zero_iff.mp hp.2
    refine ⟨k₁.trans_lt hr,by linarith only [k₃.trans (min_le_right ..),h.pos],fun he => ?_⟩
    rw [he] at k₂
    linarith only [k₃.trans (min_le_left ..),k₂,hη]
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn ((h.continuous_w b hb).mono hin)
  obtain ⟨N,hN⟩ := hS.exists_bound_of_continuousOn ((h.continuous_n b b hb hb).mono hin)
  let L := 2*K*(max M 0*max N 0 + max M 0*max N 0)
  have hL : ∀ᶠ k in atTop, double (ψ l) (ψ k) (fun y z => F.s b b y 0 z) ≤
      (∫⁻ y, ENNReal.ofReal (ψ l y))*ENNReal.ofReal L*∫⁻ y, ENNReal.ofReal (ψ k y) := by
    filter_upwards [hψ.small _ (lt_min (half_pos hη) (half_pos h.pos))] with k hk'
    rw [mul_assoc,double,← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hψ.mark k).total)]
    refine lintegral_mono fun y => ?_
    by_cases hy : ψ l y = 0
    · simp only [hy,ENNReal.ofReal_zero,zero_mul,le_refl]
    refine mul_le_mul_right ?_ _
    rw [mul_comm]
    refine mass_upper fun z hz => ?_
    have hy₁ := h₁ y hy
    have hy₂ := h₂ y hy
    have hz' := hk' z hz
    have hm (q : Point 2) (hq : ‖q‖ ≤ min (η/2) (t/2)) : (y,q) ∈ S :=
      ⟨⟨mem_closedBall_zero_iff.mpr hy₁,hy₂⟩,mem_closedBall_zero_iff.mpr hq⟩
    have h0 : ‖(0 : Point 2)‖ ≤ min (η/2) (t/2) := by
      rw [norm_zero]; exact (lt_min (half_pos hη) (half_pos h.pos)).le
    have hz₀ : (0 : Point 2) ≠ z := by
      rintro rfl
      obtain ⟨η',hη',ha⟩ := (hψ.mark k).away
      have := ha 0 hz
      rw [sub_self,norm_zero] at this
      exact absurd hη' (not_lt.mpr this)
    have g₁ := hin (hm z hz')
    have g₀ := hin (hm 0 h0)
    refine (h.point_div hb hn g₁.1 h₀ g₁.2.1 g₀.2.2 g₁.2.2 hz₀ (hk y hy₁)).trans ?_
    have w₁ := ((le_abs_self _).trans (hM _ (hm z hz'))).trans (le_max_left M 0)
    have w₀ := ((le_abs_self _).trans (hM _ (hm 0 h0))).trans (le_max_left M 0)
    have n₁ := ((le_abs_self _).trans (hN _ (hm z hz'))).trans (le_max_left N 0)
    have n₀ := ((le_abs_self _).trans (hN _ (hm 0 h0))).trans (le_max_left N 0)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact mul_le_mul w₀ n₁ (h.n_nonneg hb ..) (le_max_right ..)
    · exact mul_le_mul w₁ n₀ (h.n_nonneg hb ..) (le_max_right ..)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ (.of_forall fun _ => zero_le) hL
  have := ENNReal.Tendsto.const_mul (a := (∫⁻ y, ENNReal.ofReal (ψ l y))*ENNReal.ofReal L) hψ.light
    (.inr (ENNReal.mul_ne_top (hψ.mark l).total ENNReal.ofReal_ne_top))
  rwa [mul_zero] at this

/-- The reading seen from the second mark. -/
theorem Law.turn_w (h : Law F t) (hb : Leg t b) (hD : 0 ≤ D) (hB : Leg t B) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (hyz : ‖z-y‖ < t) (hh : Leg t (move (-y) b) ∧ move (-y) b ≤ D • B) :
    F.w b y z ≤ D*F.w B 0 (z-y) := by
  have := h.move_w b y z (-y) hb hh.1 hy hz (by rw [add_neg_cancel,norm_zero]; exact h.pos)
    (by rwa [← sub_eq_add_neg])
  rw [add_neg_cancel,← sub_eq_add_neg] at this
  rw [← this]
  exact h.w_le hh.1 hB hD hh.2 ..

theorem Law.turn_n (h : Law F t) (hb : Leg t b) (hD : 0 ≤ D) (hB : Leg t B) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (hyz : ‖z-y‖ < t) (hh : Leg t (move (-y) b) ∧ move (-y) b ≤ D • B) :
    F.n b b y z ≤ D^2*F.n B B 0 (z-y) := by
  have := h.move_n b b y z (-y) hb hb hh.1 hh.1 hy hz (by rw [add_neg_cancel,norm_zero]; exact h.pos)
    (by rwa [← sub_eq_add_neg])
  rw [add_neg_cancel,← sub_eq_add_neg] at this
  rw [← this]
  exact h.n_le hh.1 hB hD hh.2 ..

/-- Two marks in one shell on one side of the origin. -/
theorem Law.diagonal (h : Law F t) (hB : Leg t B) (hb : Leg t b) (hn : b ≠ 0) (hψ : Round F t B P Q δ φ)
    (hD : 0 ≤ D) (hh : ∀ q : Point 2, ‖q‖ ≤ δ → Leg t (move q b) ∧ move q b ≤ D • B) (hδ : 2*δ < t)
    (hK : 0 ≤ K) (hk : ∀ y : Point 2, ‖y‖ ≤ δ → (F.A b y)⁻¹ ≤ K) :
      double φ φ (fun y z => F.s b b y 0 z) ≤ ENNReal.ofReal (4*K*D^3*(P*Q)) := by
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact h.pos
  have hδt : δ < t := by linarith only [hδ,h.pos]
  have hP := hψ.bound
  have hQ := hψ.bound'
  have mw : Measurable (F.w B 0) := (h.measurable_w B hB).comp (measurable_const.prodMk measurable_id)
  have mn : Measurable (F.n B B 0) := (h.measurable_n B B hB hB).comp (measurable_const.prodMk measurable_id)
  have key (y : Point 2) (hy : φ y ≠ 0) : mass φ (fun z => F.s b b y 0 z) ≤
      ENNReal.ofReal (2*K*D^3*Q)*ENNReal.ofReal (F.w B 0 (-y)) +
        ENNReal.ofReal (2*K*D^3*P)*ENNReal.ofReal (F.n B B 0 (-y)) := by
    have hy' := hψ.tiny y hy
    have hs := hh (-y) (by rwa [norm_neg])
    have hyt := hy'.trans_lt hδt
    have ne {q : Point 2} (hq : φ q ≠ 0) : (0 : Point 2) ≠ q := by
      rintro rfl
      obtain ⟨η',hη',ha⟩ := hψ.mark.away
      have := ha 0 hq
      rw [sub_self,norm_zero] at this
      exact absurd hη' (not_lt.mpr this)
    have w₀ := h.turn_w hb hD hB hyt h₀ (by rwa [zero_sub,norm_neg]) hs
    have n₀ := h.turn_n hb hD hB hyt h₀ (by rwa [zero_sub,norm_neg]) hs
    rw [zero_sub] at w₀ n₀
    have gw := h.w_nonneg hB 0 (-y)
    have gn := h.n_nonneg hB 0 (-y)
    have hae : ∀ᵐ z : Point 2, z ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (φ z)*(ENNReal.ofReal (2*K*D^3*F.w B 0 (-y))*
          ENNReal.ofReal (F.n B B 0 (z-y)) + ENNReal.ofReal (2*K*D^3*F.n B B 0 (-y))*
            ENNReal.ofReal (F.w B 0 (z-y))) := by
          refine lintegral_mono_ae (hae.mono fun z hzy => ?_)
          by_cases hz : φ z = 0
          · simp only [hz,ENNReal.ofReal_zero,zero_mul,le_refl]
          refine mul_le_mul_right ?_ _
          have hz' := hψ.tiny z hz
          have hd : ‖z-y‖ < t := by linarith only [norm_sub_le z y,hz',hy',hδ]
          have w₁ := h.turn_w hb hD hB hyt (hz'.trans_lt hδt) hd hs
          have n₁ := h.turn_n hb hD hB hyt (hz'.trans_lt hδt) hd hs
          have gw' := h.w_nonneg hB 0 (z-y)
          have gn' := h.n_nonneg hB 0 (z-y)
          rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((h.point_div hb hn hyt h₀ (hz'.trans_lt hδt) (ne hy).symm
            hzy.symm (ne hz) (hk y hy')).trans ?_)
          have e₁ := mul_le_mul w₀ n₁ (h.n_nonneg hb ..) (by positivity)
          have e₂ := mul_le_mul w₁ n₀ (h.n_nonneg hb ..) (by positivity)
          refine (mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (by positivity)).trans_eq ?_
          ring
      _ = ENNReal.ofReal (2*K*D^3*F.w B 0 (-y))*mass φ (fun z => F.n B B 0 (z-y)) +
          ENNReal.ofReal (2*K*D^3*F.n B B 0 (-y))*mass φ (fun z => F.w B 0 (z-y)) := by
        have m₁ : Measurable fun z => ENNReal.ofReal (φ z)*ENNReal.ofReal (F.n B B 0 (z-y)) :=
          measurable_part hψ.mark.continuous (mn.comp (measurable_id.sub_const y))
        rw [mass,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left (m₁.const_mul _)]
        exact lintegral_congr fun z => by ring
      _ ≤ ENNReal.ofReal (2*K*D^3*F.w B 0 (-y))*ENNReal.ofReal Q +
          ENNReal.ofReal (2*K*D^3*F.n B B 0 (-y))*ENNReal.ofReal P :=
        add_le_add (mul_le_mul_right (hψ.cross_at y hy) _) (mul_le_mul_right (hψ.arm_at y hy) _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 2 <;> ring
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (2*K*D^3*Q)*(ENNReal.ofReal (φ y)*ENNReal.ofReal (F.w B 0 (-y))) +
        ENNReal.ofReal (2*K*D^3*P)*(ENNReal.ofReal (φ y)*ENNReal.ofReal (F.n B B 0 (-y)))) :=
          lintegral_mono fun y => by
          by_cases hy : φ y = 0
          · simp only [hy,ENNReal.ofReal_zero,zero_mul,zero_le]
          · exact (mul_le_mul_right (key y hy) _).trans_eq (by ring)
    _ = ENNReal.ofReal (2*K*D^3*Q)*mass φ (F.w B 0) + ENNReal.ofReal (2*K*D^3*P)*mass φ (F.n B B 0) := by
      have m₁ : Measurable fun y => ENNReal.ofReal (φ y)*ENNReal.ofReal (F.w B 0 (-y)) :=
        measurable_part hψ.mark.continuous (mw.comp measurable_neg)
      have e : (fun y => φ (-y)) = φ := funext hψ.even
      have e₁ := mass_neg φ (F.w B 0)
      have e₂ := mass_neg φ (F.n B B 0)
      rw [e] at e₁ e₂
      rw [lintegral_add_left (m₁.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← e₁,← e₂]
      rfl
    _ ≤ ENNReal.ofReal (2*K*D^3*Q)*ENNReal.ofReal P + ENNReal.ofReal (2*K*D^3*P)*ENNReal.ofReal Q :=
      add_le_add (mul_le_mul_right hψ.arm _) (mul_le_mul_right hψ.cross _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Every even mark within a small radius is bounded in some unit. -/
theorem Finite.round (hf : Finite F B (2*δ)) (hφ : Mark t 0 φ) (he : ∀ y, φ (-y) = φ y)
    (hs : ∀ y, φ y ≠ 0 → ‖y‖ ≤ δ) (h₀ : 0 ≤ δ) : ∃ C, Round F t B C C δ φ := by
  obtain ⟨M,hM⟩ := hφ.continuous.bounded_above_of_compact_support hφ.compact
  have key (f : Point 2 → ℝ) (y : Point 2) (hy : ‖y‖ ≤ δ) : mass φ (fun z => f (z-y)) ≤
      ENNReal.ofReal M*∫⁻ z in Metric.closedBall 0 (2*δ), ENNReal.ofReal (f z) := by
    rw [← lintegral_indicator measurableSet_closedBall,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_sub_right_eq_self _ y]
    refine lintegral_mono fun z => ?_
    by_cases hz : φ z = 0
    · simp only [hz,ENNReal.ofReal_zero,zero_mul,zero_le]
    have hz' : z-y ∈ Metric.closedBall (0:Point 2) (2*δ) := mem_closedBall_zero_iff.mpr (by
      linarith only [norm_sub_le z y,hs z hz,hy])
    rw [indicator_of_mem hz']
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z))) _
  let P := (ENNReal.ofReal M*∫⁻ z in Metric.closedBall 0 (2*δ), ENNReal.ofReal (F.w B 0 z)).toReal
  let Q := (ENNReal.ofReal M*∫⁻ z in Metric.closedBall 0 (2*δ), ENNReal.ofReal (F.n B B 0 z)).toReal
  have hP (y : Point 2) (hy : ‖y‖ ≤ δ) : mass φ (fun z => F.w B 0 (z-y)) ≤ ENNReal.ofReal (max P Q) :=
    (key _ y hy).trans ((ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.arm)).ge.trans
      (ENNReal.ofReal_le_ofReal (le_max_left ..)))
  have hQ (y : Point 2) (hy : ‖y‖ ≤ δ) : mass φ (fun z => F.n B B 0 (z-y)) ≤ ENNReal.ofReal (max P Q) :=
    (key _ y hy).trans ((ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.cross)).ge.trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..)))
  have h₁ := hP 0 (by rwa [norm_zero])
  have h₂ := hQ 0 (by rwa [norm_zero])
  simp only [sub_zero] at h₁ h₂
  exact ⟨max P Q,le_max_of_le_left ENNReal.toReal_nonneg,le_max_of_le_left ENNReal.toReal_nonneg,hφ,he,hs,h₁,h₂,fun y hy => hP y (hs y hy),
    fun y hy => hQ y (hs y hy)⟩

/-- The two legs at a pair of close marks may be exchanged. -/
theorem Shell.swap (hψ : Shell F t B C δ ψ) (h : Law F t) (hB : Leg t B) (ha : Under t B a)
    (hb : Under t B b) (hε : 0 < ε) : ∀ᶠ k in atTop,
      mass (ψ k) (F.n a b 0) ≤ mass (ψ k) (F.n b a 0) + ENNReal.ofReal ε := by
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact h.pos
  obtain ⟨D,hD,haD⟩ := ha.le
  obtain ⟨D',hD',hbD⟩ := hb.le
  have hC := hψ.bound
  let e := min 1 (ε/((D+D'+1)*(C+1)))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he₁ : e ≤ 1 := min_le_left ..
  have he₂ : (D+D'+1)*e*C ≤ ε := by
    have h₁ : e ≤ ε/((D+D'+1)*(C+1)) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁,mul_nonneg (by positivity : 0 ≤ D+D'+1) he.le]
  obtain ⟨d₁,hd₁,k₁⟩ := ha.near e he
  obtain ⟨d₂,hd₂,k₂⟩ := hb.near e he
  have m₁ : Measurable (F.n b a 0) :=
    (h.measurable_n b a hb.leg ha.leg).comp (measurable_const.prodMk measurable_id)
  filter_upwards [hψ.small _ (lt_min hd₁ hd₂)] with k hk
  obtain ⟨r,hr,hin⟩ := (hψ.mark k).inside
  calc _ ≤ mass (ψ k) (fun y => F.n b a 0 (-y) + (D+D'+1)*e*F.n B B 0 (-y)) := mass_le fun y hy => by
        have hy' := hk y hy
        obtain ⟨a₁,a₂⟩ := k₁ (-y) (by rw [norm_neg]; exact hy'.trans (min_le_left ..))
        obtain ⟨b₁,b₂⟩ := k₂ (-y) (by rw [norm_neg]; exact hy'.trans (min_le_right ..))
        have hyt := (hin y hy).trans_lt hr
        have hm := h.move_n b a y 0 (-y) hb.leg ha.leg b₁ a₁ hyt h₀ (by rwa [add_neg_cancel])
          (by rwa [zero_add,norm_neg])
        rw [add_neg_cancel,zero_add] at hm
        rw [h.symm_n a b 0 y,← hm]
        have q₁ := (h.linear_n (move (-y) a) 0 (-y) a₁).close b₁ hb.leg hB he.le b₂
        have q₂ := (h.n_right (x := 0) (y := -y) hb.leg).close a₁ ha.leg hB he.le a₂
        have q₃ := (h.n_right (x := 0) (y := -y) hB).close a₁ ha.leg hB he.le a₂
        have q₄ := (h.linear_n B 0 (-y) hB).scale_le hb.leg hB hD' hbD
        have q₅ := (h.n_right (x := 0) (y := -y) hB).scale_le ha.leg hB hD haD
        have g := h.n_nonneg hB 0 (-y)
        have q₆ := mul_le_mul_of_nonneg_left (q₃.trans (add_le_add_left q₅ _)) he.le
        have q₇ := mul_le_mul_of_nonneg_left q₄ he.le
        have q₈ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ he.le) g
        linarith only [q₁,q₂,q₆,q₇,q₈]
    _ = mass (ψ k) (F.n b a 0) + ENNReal.ofReal ((D+D'+1)*e)*mass (ψ k) (F.n B B 0) := by
      have e₀ : (fun y => ψ k (-y)) = ψ k := funext (hψ.even k)
      rw [mass_neg (ψ k) fun y => F.n b a 0 y + (D+D'+1)*e*F.n B B 0 y,e₀,← mass_mul (by positivity),mass,mass,
        mass,← lintegral_add_left (measurable_part (hψ.mark k).continuous m₁)]
      exact lintegral_congr fun y => by
        rw [ENNReal.ofReal_add ((h.linear_n a 0 y ha.leg).nonneg b hb.leg)
          (mul_nonneg (by positivity) (h.n_nonneg hB ..)),mul_add]
    _ ≤ _ := by
      refine add_le_add_right ((mul_le_mul_right (hψ.cross k) _).trans ?_) _
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
