module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed.Limit

/-! Two shells of very different sizes. Exchanging the origin with the smaller shell changes nothing in the limit, and a return from the larger shell to the smaller one has vanishing mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

variable {F : Field} {t C D δ ε : ℝ} {B a b : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {φ χ : Point 2 → ℝ}
  {x y z : Point 2}

/-- A fixed mark controls the small translates of a mark near the origin. -/
theorem Mark.cover (hφ : Mark t 0 φ) : ∃ χ, Mark t 0 χ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Point 2, ‖h‖ ≤ δ → move h φ ≤ φ + ε • χ := by
  obtain ⟨r,hr,h₁⟩ := hφ.inside
  obtain ⟨η,hη,h₂⟩ := hφ.away
  simp only [sub_zero] at h₂
  have hd : 0 < (t-r)/2 := by linarith only [hr]
  let χ : Point 2 → ℝ := fun z => max 0 (min ((‖z‖-η/4)*(4/η)) ((r+(t-r)*(3/4)-‖z‖)*(4/(t-r))))
  have ht : 0 < t-r := by linarith only [hr]
  have hχ : ∀ z, χ z ≠ 0 → η/4 < ‖z‖ ∧ ‖z‖ < r+(t-r)*(3/4) := by
    intro z hz
    have hp : 0 < min ((‖z‖-η/4)*(4/η)) ((r+(t-r)*(3/4)-‖z‖)*(4/(t-r))) := by
      by_contra! hn
      exact hz (max_eq_left hn)
    have h₃ := pos_of_mul_pos_left (hp.trans_le (min_le_left ..)) (by positivity : (0:ℝ) ≤ 4/η)
    have h₄ := pos_of_mul_pos_left (hp.trans_le (min_le_right ..)) (by positivity : (0:ℝ) ≤ 4/(t-r))
    exact ⟨by linarith only [h₃],by linarith only [h₄]⟩
  have hone (z : Point 2) (h₃ : η/2 ≤ ‖z‖) (h₄ : ‖z‖ ≤ r+(t-r)/2) : 1 ≤ χ z := by
    refine le_max_of_le_right (le_min ?_ ?_)
    · rw [mul_div_assoc',le_div_iff₀ hη]
      linarith only [h₃]
    · rw [mul_div_assoc',le_div_iff₀ ht]
      linarith only [h₄]
  refine ⟨χ,⟨continuous_const.max (((continuous_norm.sub continuous_const).mul continuous_const).min
    ((continuous_const.sub continuous_norm).mul continuous_const)),fun z => le_max_left ..,
    ⟨r+(t-r)*(3/4),by linarith only [ht],fun z hz => (hχ z hz).2.le⟩,⟨η/4,by positivity,fun z hz => by
      rw [sub_zero]; exact (hχ z hz).1.le⟩⟩,fun ε hε => ?_⟩
  have hk : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r)
    fun z hz => by
      by_contra hn
      exact hz (mem_closedBall_zero_iff.mpr (h₁ z hn))
  obtain ⟨d,hd',hu⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hφ.continuous) ε hε
  refine ⟨min (d/2) (min (η/2) ((t-r)/2)),lt_min (half_pos hd') (lt_min (half_pos hη) hd),
    fun h hh z => ?_⟩
  have k₁ := hh.trans (min_le_left ..)
  have k₂ := hh.trans ((min_le_right ..).trans (min_le_left ..))
  have k₃ := hh.trans ((min_le_right ..).trans (min_le_right ..))
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hz : φ (z-h) = 0
  · rw [move,hz]
    exact add_nonneg (hφ.nonneg z) (mul_nonneg hε.le (le_max_left ..))
  have h₃ := h₂ _ hz
  have h₄ := h₁ _ hz
  have h₅ := hone z (by linarith only [h₃,k₂,norm_sub_le z h])
    (by linarith only [h₄,k₃,norm_le_norm_add_norm_sub' z h,norm_sub_rev z h,norm_le_norm_sub_add z h])
  have h₆ := hu (a := z-h) (b := z) (by
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]; linarith only [k₁,hd'])
  rw [Real.dist_eq] at h₆
  have h₇ := mul_le_mul_of_nonneg_left h₅ hε.le
  change φ (z-h) ≤ _
  linarith only [(abs_lt.mp h₆).2,h₇]

/-- The smaller shell may take the place of the origin. -/
theorem Shell.same (hψ : Shell F t B C δ ψ) (h : Law F t) (hB : Leg t B) (hb : Under t B b) (hn : B ≠ 0)
    (l : ℕ) (hε : 0 < ε) : ∀ᶠ k in atTop, double (ψ k) (ψ l) (fun y z => F.s b b y 0 z) ≤
      double (ψ k) (ψ l) (F.s b b 0) + ENNReal.ofReal ε := by
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact h.pos
  obtain ⟨χ,hχ,hcover⟩ := (hψ.mark l).cover
  obtain ⟨D,hD,hbD⟩ := hb.le
  have hω := (hψ.mark l).add hχ
  obtain ⟨g₁,g₂,_⟩ := h.form B B 0 _ hB hB h₀ hω
  let P := (mass (ψ l+χ) (F.w B 0)).toReal
  let Q := (mass (ψ l+χ) (F.n B B 0)).toReal
  let M := 2*(C*Q+P*C)/F.A B 0
  have hA := h.positive_A B 0 hB hn h₀
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hC := hψ.bound
  have hM : 0 ≤ M := by positivity
  have hbig (k : ℕ) : double (ψ k) (ψ l+χ) (F.s B B 0) ≤ ENNReal.ofReal M :=
    h.split_le hB hn hC hC hP hQ (hψ.mark k) hω (hψ.arm k) (hψ.cross k)
      (ENNReal.ofReal_toReal g₁).ge (ENNReal.ofReal_toReal g₂).ge
  let e := min 1 (ε/((D^2+2*D+1+1)*(M+1)))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he₁ : e ≤ 1 := min_le_left ..
  have he₂ : (D^2+2*D+1)*e*M ≤ ε := by
    have h₁ : e ≤ ε/((D^2+2*D+1+1)*(M+1)) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at h₁
    refine le_trans ?_ h₁
    rw [show (D^2+2*D+1)*e*M = e*((D^2+2*D+1)*M) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only) (by linarith only) hM (by positivity)) he.le
  obtain ⟨d₁,hd₁,k₁⟩ := hcover e he
  obtain ⟨d₂,hd₂,k₂⟩ := hb.near e he
  obtain ⟨r,hr,hin⟩ := (hψ.mark l).inside
  filter_upwards [hψ.small _ (lt_min hd₁ (lt_min hd₂ (half_pos (sub_pos.mpr hr))))] with k hk
  have hs₁ : Measurable (F.s b b 0).uncurry :=
    (h.measurable_s b b hb.leg hb.leg).comp (measurable_const (a := (0:Point 2)) |>.prodMk measurable_id)
  have hs₂ : Measurable (F.s B B 0).uncurry :=
    (h.measurable_s B B hB hB).comp (measurable_const (a := (0:Point 2)) |>.prodMk measurable_id)
  have key (y : Point 2) (hy : ψ k y ≠ 0) : mass (ψ l) (fun z => F.s b b y 0 z) ≤
      mass (ψ l) (F.s b b 0 (-y)) +
        ENNReal.ofReal ((D^2+2*D+1)*e)*mass (ψ l+χ) (F.s B B 0 (-y)) := by
    have hy' := hk y hy
    have j₁ := hy'.trans (min_le_left ..)
    have j₂ := hy'.trans ((min_le_right ..).trans (min_le_left ..))
    have j₃ := hy'.trans ((min_le_right ..).trans (min_le_right ..))
    have hyt : ‖y‖ < t := by linarith only [j₃,hr,h.pos,hr,(norm_nonneg y),hψ.tiny k y hy,
      ((hψ.mark k).inside.choose_spec.2 y hy).trans_lt (hψ.mark k).inside.choose_spec.1]
    obtain ⟨hb',hb''⟩ := k₂ (-y) (by rwa [norm_neg])
    have p₁ : mass (ψ l) (fun z => F.s b b y 0 z) ≤ mass (ψ l) (fun z =>
        F.s b b 0 (-y) (z+-y) + (2*D*e+e^2)*F.s B B 0 (-y) (z+-y)) := mass_le fun z hz => by
      have hz' := hin z hz
      have hm := h.move_s b b y 0 z (-y) hb.leg hb.leg hb' hb' hyt h₀ (hz'.trans_lt hr)
        (by rwa [add_neg_cancel]) (by rwa [zero_add,norm_neg])
        (by linarith only [norm_add_le z (-y),hz',j₃,hr,norm_neg y,sub_pos.mpr hr])
      rw [add_neg_cancel,zero_add] at hm
      rw [← hm]
      have q₁ := (h.linear_s (move (-y) b) 0 (-y) (z+-y) hb').close hb' hb.leg hB he.le hb''
      have q₂ := (h.s_right (x := 0) (y := -y) (z := z+-y) hb.leg).close hb' hb.leg hB he.le hb''
      have q₃ := (h.s_right (x := 0) (y := -y) (z := z+-y) hB).close hb' hb.leg hB he.le hb''
      have q₄ := (h.s_right (x := 0) (y := -y) (z := z+-y) hB).scale_le hb.leg hB hD hbD
      have q₅ := (h.linear_s B 0 (-y) (z+-y) hB).scale_le hb.leg hB hD hbD
      have q₆ := mul_le_mul_of_nonneg_left q₃ he.le
      have q₇ := mul_le_mul_of_nonneg_left q₄ he.le
      have q₈ := mul_le_mul_of_nonneg_left q₅ he.le
      linarith only [q₁,q₂,q₆,q₇,q₈]
    refine p₁.trans ?_
    rw [mass_move (-y) (ψ l) fun z => F.s b b 0 (-y) z + (2*D*e+e^2)*F.s B B 0 (-y) z]
    have m₁ : Measurable (F.s b b 0 (-y)) := hs₁.comp (measurable_const.prodMk measurable_id)
    have m₂ : Measurable (F.s B B 0 (-y)) := hs₂.comp (measurable_const.prodMk measurable_id)
    have m₃ : Measurable fun z => F.s b b 0 (-y) z + (2*D*e+e^2)*F.s B B 0 (-y) z :=
      m₁.add (m₂.const_mul _)
    calc _ ≤ mass (ψ l+e • χ) (fun z => F.s b b 0 (-y) z + (2*D*e+e^2)*F.s B B 0 (-y) z) :=
          mass_mono fun z _ => ⟨k₁ (-y) (by rwa [norm_neg]) z,le_rfl⟩
      _ = mass (ψ l) (F.s b b 0 (-y)) + (mass (ψ l) (fun z => (2*D*e+e^2)*F.s B B 0 (-y) z) +
          mass (e • χ) (fun z => F.s b b 0 (-y) z + (2*D*e+e^2)*F.s B B 0 (-y) z)) := by
        rw [mass_window (hψ.mark l).nonneg (smul_nonneg he.le hχ.nonneg) (hψ.mark l).continuous m₃,
          ← add_assoc]
        congr 1
        rw [mass,mass,mass,← lintegral_add_left (measurable_part (hψ.mark l).continuous m₁)]
        exact lintegral_congr fun z => by
          rw [ENNReal.ofReal_add ((h.linear_s b 0 (-y) z hb.leg).nonneg b hb.leg)
            (mul_nonneg (by positivity) ((h.linear_s B 0 (-y) z hB).nonneg B hB)),mul_add]
      _ ≤ _ := by
        refine add_le_add_right ?_ _
        have r₁ : mass (e • χ) (fun z => F.s b b 0 (-y) z + (2*D*e+e^2)*F.s B B 0 (-y) z) ≤
            ENNReal.ofReal ((D^2+2*D+1)*e)*mass χ (F.s B B 0 (-y)) := by
          have r₀ : ENNReal.ofReal ((D^2+2*D+1)*e) = ENNReal.ofReal e*ENNReal.ofReal (D^2+2*D+1) := by
            rw [mul_comm,ENNReal.ofReal_mul he.le]
          rw [mass_scale he.le,r₀,mul_assoc (ENNReal.ofReal e)]
          refine mul_le_mul_right ?_ _
          rw [← mass_mul (by positivity : 0 ≤ D^2+2*D+1)]
          refine mass_le fun z _ => ?_
          have q₁ := h.s_le hb.leg hB hD hbD 0 (-y) z
          have q₂ := (h.linear_s B 0 (-y) z hB).nonneg B hB
          have q₃ := mul_le_mul_of_nonneg_right (show 2*D*e+e^2 ≤ 2*D+1 by
            have := mul_le_mul_of_nonneg_left he₁ hD
            have := mul_le_mul he₁ he₁ he.le zero_le_one
            linarith only [mul_le_mul_of_nonneg_left he₁ hD,this,sq e]) q₂
          linarith only [q₁,q₃]
        have r₂ : mass (ψ l) (fun z => (2*D*e+e^2)*F.s B B 0 (-y) z) ≤
            ENNReal.ofReal ((D^2+2*D+1)*e)*mass (ψ l) (F.s B B 0 (-y)) := by
          rw [mass_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have := mul_le_mul_of_nonneg_right he₁ he.le
          linarith only [this,mul_nonneg (sq_nonneg D) he.le,sq e]
        rw [mass_window (hψ.mark l).nonneg hχ.nonneg (hψ.mark l).continuous m₂,mul_add]
        exact add_le_add r₂ r₁
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (ψ k y)*(mass (ψ l) (F.s b b 0 (-y)) +
        ENNReal.ofReal ((D^2+2*D+1)*e)*mass (ψ l+χ) (F.s B B 0 (-y))) := lintegral_mono fun y => by
          by_cases hy : ψ k y = 0
          · simp only [hy,ENNReal.ofReal_zero,zero_mul,le_refl]
          · exact mul_le_mul_right (key y hy) _
    _ = double (ψ k) (ψ l) (F.s b b 0) +
        ENNReal.ofReal ((D^2+2*D+1)*e)*double (ψ k) (ψ l+χ) (F.s B B 0) := by
      have hf : Measurable fun y => ENNReal.ofReal (ψ k y)*mass (ψ l) (F.s b b 0 y) :=
        (hψ.mark k).continuous.measurable.ennreal_ofReal.mul
          (measurable_mass (hψ.mark l).continuous hs₁)
      rw [double,double,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hf]
      refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_neg_eq_self fun y =>
        ENNReal.ofReal (ψ k y)*mass (ψ l) (F.s b b 0 y) + ENNReal.ofReal ((D^2+2*D+1)*e)*
          (ENNReal.ofReal (ψ k y)*mass (ψ l+χ) (F.s B B 0 y)))
      rw [hψ.even]
      ring
    _ ≤ _ := by
      refine add_le_add_right ((mul_le_mul_right (hbig k) _).trans ?_) _
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
