module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Cone

/-! Shells in a narrow cone with uniform bounds and a fixed amount of arms exist at arbitrarily small scales. They form a complete setting for the comparison of leg windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

variable {F : Field} {t r η κ ε : ℝ} {K : Set (Point 2)} {y : Point 2} {b : Point 2 → ℝ}

/-- A cutoff to the cone, equal to one on the cone of half the slope. -/
def slot (κ : ℝ) (y : Point 2) : ℝ := max 0 (min 1 (2*(κ*|y 0|-max |y 1| |y 2|)/(κ*‖y‖)))

theorem slot_one (hκ : 0 < κ) (hκ' : κ ≤ 1) (hy : y ∈ slim (κ/2)) : slot κ y = 1 := by
  obtain ⟨h₁,h₂⟩ := hy
  have h₀ : 0 < |y 0| := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ κ/2 by positivity) hn
    linarith only [this,h₁,abs_nonneg (y 1)]
  have hm : κ/2*|y 0| ≤ |y 0| := mul_le_of_le_one_left h₀.le (by linarith only [hκ'])
  have hn : ‖y‖ ≤ |y 0| := (pi_norm_le_iff_of_nonneg h₀.le).mpr fun i => by
    rw [Real.norm_eq_abs]
    fin_cases i
    exacts [le_rfl,h₁.le.trans hm,h₂.le.trans hm]
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr fun h => by simp [h] at h₀
  rw [slot,min_eq_left ?_,max_eq_right zero_le_one]
  rw [one_le_div (by positivity)]
  have := max_lt h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left hn hκ.le
  linarith only [this,h₃]

theorem slot_support (hκ : 0 < κ) (h : slot κ y ≠ 0) : y ∈ slim κ := by
  have hp : 0 < 2*(κ*|y 0|-max |y 1| |y 2|)/(κ*‖y‖) := by
    by_contra! hn
    exact h (max_eq_left ((min_le_right ..).trans hn))
  have h₁ := pos_of_mul_pos_left (div_eq_mul_inv (2*(κ*|y 0|-max |y 1| |y 2|)) _ ▸ hp) (by positivity)
  have h₂ : max |y 1| |y 2| < κ*|y 0| := by linarith only [h₁]
  exact max_lt_iff.mp h₂

theorem slot_continuous (hκ : 0 < κ) : ContinuousOn (slot κ) {0}ᶜ := by
  refine (by fun_prop : Continuous fun x : ℝ => max 0 (min 1 x)).comp_continuousOn (ContinuousOn.div
    (Continuous.continuousOn ?_) (continuous_const.mul continuous_norm).continuousOn fun y hy =>
      mul_ne_zero hκ.ne' (norm_ne_zero_iff.mpr hy))
  exact continuous_const.mul ((continuous_const.mul (continuous_apply 0).abs).sub
    ((continuous_apply 1).abs.max (continuous_apply 2).abs))

theorem slot_even (y : Point 2) : slot κ (-y) = slot κ y := by
  simp only [slot,Pi.neg_apply,abs_neg,norm_neg]

/-- One annular mark in the cone. -/
def notch (κ η r : ℝ) (y : Point 2) : ℝ := slot κ y*plateau η r y

theorem notch_nonneg : 0 ≤ notch κ η r := fun y => mul_nonneg (le_max_left ..) (plateau_nonneg y)

theorem notch_le (y : Point 2) : notch κ η r y ≤ 1 :=
  (mul_le_of_le_one_left (plateau_nonneg y) (max_le zero_le_one (min_le_left ..))).trans (plateau_le y)

theorem notch_mark (hκ : 0 < κ) (hη : 0 < η) (hr : 0 < r) (h : 2*r < t) : Mark t 0 (notch κ η r) := by
  have hz (y) (hy : notch κ η r y ≠ 0) : η/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2*r :=
    plateau_support hη hr (right_ne_zero_of_mul hy)
  refine ⟨?_,notch_nonneg,⟨2*r,h,fun y hy => (hz y hy).2⟩,⟨η/2,by positivity,fun y hy => by
    rw [sub_zero]; exact (hz y hy).1⟩⟩
  refine ((slot_continuous hκ).mul plateau_continuous.continuousOn).continuous_of_tsupport_subset
    isOpen_compl_singleton fun y hy h₀ => ?_
  rw [mem_singleton_iff] at h₀
  subst h₀
  have hc : tsupport (notch κ η r) ⊆ {y | η/2 ≤ ‖y‖} :=
    closure_minimal (fun y hy => (hz y hy).1) (isClosed_le continuous_const continuous_norm)
  have := hc hy
  rw [mem_ofPred_eq,norm_zero] at this
  linarith only [this,hη]

/-- One shell at an arbitrarily small scale. -/
theorem Frame.shell (S : Frame F K t) (hκ : 0 < κ) (hκ' : κ ≤ 1) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ, Round F t (tower K t (1/2)) C C ε φ ∧ (∀ y, φ y ≠ 0 → y ∈ slim κ) ∧
      ENNReal.ofReal c ≤ mass φ (F.w (tower K t (1/2)) 0) := by
  have h := S.law
  have ht := h.pos
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  let b := tower K t (1/2)
  have hb : Leg t b := S.leg half
  obtain ⟨C,hC,hr⟩ := S.radii
  obtain ⟨M,δ,hM,hδ,hs⟩ := S.slim_mass (show 0 < κ/2 by positivity)
  refine ⟨C,1/(2*(M+1)),hC,by positivity,fun ε hε => ?_⟩
  obtain ⟨r,hr₀,hr₁,hu,h₁,h₂⟩ := hr (min (min (ε/6) δ) (t/32)) (by positivity)
  have r₁ : r ≤ ε/6 := (hr₁.trans_le ((min_le_left ..).trans (min_le_left ..))).le
  have r₂ : r ≤ δ := (hr₁.trans_le ((min_le_left ..).trans (min_le_right ..))).le
  have r₃ : r ≤ t/32 := (hr₁.trans_le (min_le_right ..)).le
  set u := (armBall F K t r).toReal with hu'
  have hA : armBall F K t r = ENNReal.ofReal u := (ENNReal.ofReal_toReal fun he => by
    rw [hu',he,ENNReal.toReal_top] at hu; exact lt_irrefl _ hu).symm
  let f : Point 2 → ℝ≥0∞ := (slim (κ/2)).indicator fun y => ENNReal.ofReal (F.w b 0 y)
  have hW : ENNReal.ofReal (u/(M+1)) ≤ ∫⁻ y in closedBall 0 (3*r), f y := by
    have h₃ := hs r r₂
    rw [hA,inter_comm,← setLIntegral_indicator (slim_open _).measurableSet] at h₃
    have h₄ : ENNReal.ofReal u ≤ ENNReal.ofReal (M+1)*∫⁻ y in closedBall 0 (3*r), f y :=
      h₃.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only)) _)
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_of_le_mul' h₄
  obtain ⟨η,hη,hη',hlow⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 3*r ∧ ENNReal.ofReal (u/(2*(M+1))) ≤
      ∫⁻ y in {y | η ≤ ‖y‖ ∧ ‖y‖ ≤ 3*r}, f y := by
    by_contra! hn
    have := hW.trans (ball_le (by positivity) fun η h₁ h₂ => (hn η h₁ h₂).le)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have hh : u/(2*(M+1)) = u/(M+1)/2 := by field_simp
    have hp : 0 < u/(M+1) := by positivity
    linarith only [this,hh,hp]
  let φ : Point 2 → ℝ := (1/u) • notch κ η (3*r)
  have hu₀ : 0 ≤ 1/u := by positivity
  have hsup (y) (hy : notch κ η (3*r) y ≠ 0) : notch κ η (3*r) y ≤ 1 ∧ ‖y‖ ≤ 6*r := ⟨notch_le y,
    (plateau_support hη (by positivity) (right_ne_zero_of_mul hy)).2.trans_eq (by ring)⟩
  have hz (y) (hy : φ y ≠ 0) : notch κ η (3*r) y ≠ 0 := right_ne_zero_of_mul hy
  have hmark : Mark t 0 (notch κ η (3*r)) := notch_mark hκ hη (by positivity) (by linarith only [r₃,ht])
  have b₁ (y : Point 2) : F.w b 0 y ≤ F.w (tower K t 1) 0 y := (h.linear_w 0 y).mono hb (S.leg le_rfl)
    (tower_mono half)
  have b₂ (y : Point 2) : F.n b b 0 y ≤ F.n (tower K t (1/2+16*r/t)) (tower K t (1/2+16*r/t)) 0 y := by
    have s₁ : 16*r/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith only [r₃])
    have s₂ : 0 ≤ 16*r/t := by positivity
    have hB : Leg t (tower K t (1/2+16*r/t)) := S.leg (by linarith only [s₁])
    have hle : b ≤ (1:ℝ) • tower K t (1/2+16*r/t) := by
      rw [one_smul]; exact tower_mono (by linarith only [s₂])
    exact (h.n_le hb hB zero_le_one hle 0 y).trans_eq (by rw [one_pow,one_mul])
  have unit {X : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal (C*u)) : ENNReal.ofReal (1/u)*X ≤ ENNReal.ofReal C := by
    refine (mul_le_mul_right hX _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hu₀]
    congr 1
    field_simp
  have c₁ (R : ℝ) (hR : R ≤ 16*r) : ∫⁻ y in closedBall 0 R, ENNReal.ofReal (F.w b 0 y) ≤ ENNReal.ofReal (C*u) :=
    ((lintegral_mono fun y => ENNReal.ofReal_le_ofReal (b₁ y)).trans (armBall_mono hR)).trans h₁
  have c₂ (R : ℝ) (hR : R ≤ 16*r) : ∫⁻ y in closedBall 0 R, ENNReal.ofReal (F.n b b 0 y) ≤ ENNReal.ofReal (C*u) :=
    ((lintegral_mono fun y => ENNReal.ofReal_le_ofReal (b₂ y)).trans
      (lintegral_mono_set (closedBall_subset_closedBall hR))).trans h₂
  refine ⟨φ,⟨hC,hC,hmark.smul hu₀,fun y => ?_,fun y hy => (hsup y (hz y hy)).2.trans (by linarith only [r₁]),?_,?_,
    fun y hy => ?_,fun y hy => ?_⟩,fun y hy => slot_support hκ (left_ne_zero_of_mul (hz y hy)),?_⟩
  · change 1/u*notch κ η (3*r) (-y) = 1/u*notch κ η (3*r) y
    rw [notch,notch,slot_even,plateau_even]
  · rw [mass_scale hu₀]
    exact unit ((mass_ball hsup _).trans (c₁ _ (by linarith only [hr₀])))
  · rw [mass_scale hu₀]
    exact unit ((mass_ball hsup _).trans (c₂ _ (by linarith only [hr₀])))
  · rw [mass_scale hu₀]
    exact unit ((mass_ball_at hsup _ (hsup y (hz y hy)).2).trans (c₁ _ (by linarith only [hr₀])))
  · rw [mass_scale hu₀]
    exact unit ((mass_ball_at hsup _ (hsup y (hz y hy)).2).trans (c₂ _ (by linarith only [hr₀])))
  · rw [mass_scale hu₀]
    calc _ = ENNReal.ofReal (1/u)*ENNReal.ofReal (u/(2*(M+1))) := by
          rw [← ENNReal.ofReal_mul hu₀]; congr 1; field_simp
      _ ≤ _ := by
        refine mul_le_mul_right (hlow.trans ?_) _
        have hms : MeasurableSet {y : Point 2 | η ≤ ‖y‖ ∧ ‖y‖ ≤ 3*r} :=
          (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
        rw [← lintegral_indicator hms]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ {y : Point 2 | η ≤ ‖y‖ ∧ ‖y‖ ≤ 3*r}
        · rw [indicator_of_mem hy]
          by_cases hy' : y ∈ slim (κ/2)
          · rw [show f y = ENNReal.ofReal (F.w b 0 y) from indicator_of_mem hy' _,notch,
              slot_one hκ hκ' hy',plateau_one hη (by positivity) hy.1 hy.2,mul_one,ENNReal.ofReal_one,one_mul]
          · rw [show f y = 0 from indicator_of_notMem hy' _]; exact zero_le
        · rw [indicator_of_notMem hy]; exact zero_le

theorem Held.shrink {B : Point 2 → ℝ} {δ δ' : ℝ} (h : Held t B δ b) (hh : δ' ≤ δ) : Held t B δ' b := by
  obtain ⟨D,hD,h₁,h₂⟩ := h.shift
  exact ⟨h.toUnder,D,hD,h₁,fun q hq => h₂ q (hq.trans hh)⟩

/-- A complete setting of shells in the cone. -/
theorem Frame.setting (S : Frame F K t) (hκ : 0 < κ) (hκ' : κ ≤ 1) : ∃ (C δ c : ℝ) (ψ : ℕ → Point 2 → ℝ),
    δ ≤ t/4 ∧ 0 < c ∧ (∀ V : Ultrafilter ℕ, (V:Filter ℕ) ≤ atTop →
      Setting F t (tower K t (1/2)) C δ ψ V) ∧ (∀ k y, ψ k y ≠ 0 → y ∈ slim κ) ∧
        ∀ k, ENNReal.ofReal c ≤ mass (ψ k) (F.w (tower K t (1/2)) 0) := by
  have h := S.law
  have ht := h.pos
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨C,c,hC,hc,hs⟩ := S.shell hκ hκ'
  obtain ⟨δ₁,hδ₁,hfin⟩ := S.near.finite _ (S.leg half)
  choose d hd hblow using fun k : ℕ => S.near.blow _ (S.leg half) S.full ((k:ℝ)+1)
  let δ := min (δ₁/2) (t/4)
  have hδ : 0 < δ := by positivity
  choose ψ h₁ h₂ h₃ using fun k : ℕ => hs (min δ (min (d k) (1/((k:ℝ)+1)))) (by have := hd k; positivity)
  have hz : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have d₁ (k y) (hy : ψ k y ≠ 0) : ‖y‖ ≤ δ := ((h₁ k).tiny y hy).trans (min_le_left ..)
  have d₂ (k y) (hy : ψ k y ≠ 0) : ‖y‖ ≤ d k := ((h₁ k).tiny y hy).trans ((min_le_right ..).trans (min_le_left ..))
  have d₃ (k y) (hy : ψ k y ≠ 0) : ‖y‖ ≤ 1/((k:ℝ)+1) :=
    ((h₁ k).tiny y hy).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨C,δ,c,ψ,min_le_right ..,hc,fun V hV => ⟨h,S.timed,S.leg half,S.nonzero le_rfl,⟨fun k => ?_,fun ε hε => ?_,?_⟩,
    ⟨?_,?_⟩,hδ.le,by linarith only [min_le_right (δ₁/2) (t/4),ht],hV⟩,h₂,h₃⟩
  · have := h₁ k
    exact ⟨hC,hC,this.mark,this.even,d₁ k,this.arm,this.cross,this.arm_at,this.cross_at⟩
  · filter_upwards [hz.eventually (gt_mem_nhds hε)] with k hk y hy
    exact (d₃ k y hy).trans hk.le
  · have hle (k : ℕ) : ∫⁻ y, ENNReal.ofReal (ψ k y) ≤ ENNReal.ofReal (C*(1/((k:ℝ)+1))) := by
      have hlow := mass_lower (ψ := ψ k) (f := F.w (tower K t (1/2)) 0) (K := (k:ℝ)+1) fun y hy =>
        hblow k y (fun h₀ => by
          obtain ⟨η,hη,ha⟩ := (h₁ k).mark.away
          have := ha y hy
          rw [h₀,sub_zero,norm_zero] at this
          exact absurd hη (not_lt.mpr this)) (d₂ k y hy)
      have hp : (0:ℝ) < (k:ℝ)+1 := by positivity
      rw [mul_one_div,ENNReal.ofReal_div_of_pos hp,ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hp).ne')
        (.inl ENNReal.ofReal_ne_top)]
      exact hlow.trans (h₁ k).arm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := ENNReal.tendsto_ofReal (hz.const_mul C)
    rwa [mul_zero,ENNReal.ofReal_zero] at this
  · exact ne_top_of_le_ne_top hfin.arm (lintegral_mono_set (closedBall_subset_closedBall (by
      linarith only [min_le_left (δ₁/2) (t/4)])))
  · exact ne_top_of_le_ne_top hfin.cross (lintegral_mono_set (closedBall_subset_closedBall (by
      linarith only [min_le_left (δ₁/2) (t/4)])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
