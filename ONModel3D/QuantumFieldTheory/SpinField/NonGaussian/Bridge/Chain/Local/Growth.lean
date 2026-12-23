module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Radius

/-! The masses of arms and of crossed marks in balls around the origin, for the family of leg windows. At infinitely many radii the crossed mass in a much larger ball is bounded by the arms in the ball itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

variable {F : Field} {t r s η : ℝ} {K : Set (Point 2)} {f g : Point 2 → ℝ}

/-- The mass of the arms in a ball for the largest leg window. -/
def armBall (F : Field) (K : Set (Point 2)) (t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in closedBall 0 r, ENNReal.ofReal (F.w (tower K t 1) 0 y)

/-- The crossed mass in a ball for the leg window which belongs to its radius. -/
def crossBall (F : Field) (K : Set (Point 2)) (t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in closedBall 0 r, ENNReal.ofReal (F.n (tower K t (1/2+r/t)) (tower K t (1/2+r/t)) 0 y)

/-- The geometry of the leg windows. -/
structure Frame (F : Field) (K : Set (Point 2)) (t : ℝ) : Prop where
  law : Law F t
  timed : Timed F t
  near : Near F t
  compact : IsCompact K
  inhabited : K.Nonempty
  clear : ∀ q ∈ K, 4*t ≤ ‖q‖
  full : 0 < F.J (tower K t (1/2)) (tower K t (1/2)) 0

theorem mass_ball {φ : Point 2 → ℝ} (h : ∀ y, φ y ≠ 0 → φ y ≤ 1 ∧ ‖y‖ ≤ r) (f : Point 2 → ℝ) :
    mass φ f ≤ ∫⁻ y in closedBall 0 r, ENNReal.ofReal (f y) := by
  rw [← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun y => ?_
  by_cases hy : φ y = 0
  · simp only [hy,ENNReal.ofReal_zero,zero_mul,zero_le]
  rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (h y hy).2)]
  exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr (h y hy).1) _).trans_eq (one_mul _)

theorem mass_ball_at {φ : Point 2 → ℝ} (h : ∀ y, φ y ≠ 0 → φ y ≤ 1 ∧ ‖y‖ ≤ r) (f : Point 2 → ℝ) {y : Point 2}
    (hy : ‖y‖ ≤ r) : mass φ (fun z => f (z-y)) ≤ ∫⁻ y in closedBall 0 (2*r), ENNReal.ofReal (f y) := by
  have := mass_move (-y) φ f
  simp only [← sub_eq_add_neg] at this
  rw [this]
  refine mass_ball (fun z hz => ⟨(h _ hz).1,?_⟩) f
  have h₁ := (h _ hz).2
  linarith only [h₁,hy,norm_sub_norm_le z (-y),norm_neg y]

theorem armBall_mono (h : r ≤ s) : armBall F K t r ≤ armBall F K t s :=
  lintegral_mono_set (closedBall_subset_closedBall h)

namespace Frame
variable (S : Frame F K t)
include S

theorem leg (hs : s ≤ 1) : Leg t (tower K t s) :=
  (tower_leg S.compact S.inhabited S.clear S.law.pos hs).weaken (by linarith only [S.law.pos])

theorem nonzero (hs : 1/2 ≤ s) : tower K t s ≠ 0 := by
  intro h
  exact tower_nonzero S.inhabited S.law.pos (le_antisymm ((tower_mono hs).trans_eq h) tower_nonneg)

theorem full_le (hs : 1/2 ≤ s) (hs' : s ≤ 1) : 0 < F.J (tower K t s) (tower K t s) 0 :=
  S.full.trans_le ((S.law.J_le (S.leg (by norm_num)) (S.leg hs') zero_le_one (by
    rw [one_smul]; exact tower_mono hs) 0).trans_eq (by rw [one_pow,one_mul]))

theorem crossBall_mono (h : r ≤ s) (hs : s ≤ t/2) : crossBall F K t r ≤ crossBall F K t s := by
  have ht := S.law.pos
  have h₁ : 1/2+r/t ≤ 1/2+s/t := add_le_add_right (div_le_div_of_nonneg_right h ht.le) _
  have h₂ : 1/2+s/t ≤ 1 := by
    have := (div_le_iff₀ ht).mpr (hs.trans_eq (by ring) : s ≤ 1/2*t)
    linarith only [this]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans
    (lintegral_mono_set (closedBall_subset_closedBall h))
  exact (S.law.n_le (S.leg (h₁.trans h₂)) (S.leg h₂) zero_le_one
    (by rw [one_smul]; exact tower_mono h₁) 0 y).trans_eq (by ring)

/-- The crossed mass is a geometric mean at the next radius. -/
theorem square : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → 8*r ≤ t/2 → armBall F K t (4*r) ≠ ⊤ →
    crossBall F K t (4*r) ≠ ⊤ → (crossBall F K t r).toReal^2 ≤
      C*((armBall F K t (4*r)).toReal*(crossBall F K t (4*r)).toReal) := by
  have h := S.law
  have ht := h.pos
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact ht
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨M,hM,hm⟩ := h.inverse_bound (S.leg half) (S.nonzero le_rfl) (half_lt_self ht)
  let J := F.J (tower K t 1) (tower K t 1) 0
  have hJ : 0 ≤ J := (S.full_le half le_rfl).le
  refine ⟨6*J*M,by positivity,fun r hr hr' hE hF => ?_⟩
  let P := (armBall F K t (4*r)).toReal
  let Q := (crossBall F K t (4*r)).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have s₁ : 1/2+4*r/t ≤ 1 := by
    have := (div_le_iff₀ ht).mpr (by linarith only [hr',hr] : 4*r ≤ 1/2*t)
    linarith only [this]
  have s₂ : r/t ≤ 4*r/t := div_le_div_of_nonneg_right (by linarith only [hr]) ht.le
  have s₃ : 0 ≤ r/t := by positivity
  let b := tower K t (1/2+r/t)
  let B := tower K t (1/2+4*r/t)
  have hb : Leg t b := S.leg (by linarith only [s₁,s₂])
  have hB : Leg t B := S.leg s₁
  have hb₀ : b ≠ 0 := S.nonzero (by linarith only [s₃])
  have hbB : b ≤ (1:ℝ) • B := by rw [one_smul]; exact tower_mono (by linarith only [s₂])
  have hBt : B ≤ (1:ℝ) • tower K t 1 := by rw [one_smul]; exact tower_mono s₁
  have hk (y : Point 2) (hy : ‖y‖ ≤ 2*r) : (F.A b y)⁻¹ ≤ M := by
    have hy' : ‖y‖ < t := by linarith only [hy,hr',hr,ht]
    refine le_trans (inv_anti₀ (h.positive_A _ y (S.leg half) (S.nonzero le_rfl) hy') ?_)
      (hm y (by linarith only [hy,hr',hr]))
    exact (h.linear_A y).mono (S.leg half) hb (tower_mono (by linarith only [s₃]))
  have key (η : ℝ) (hη : 0 < η) (hη' : η ≤ r) :
      ∫⁻ y in {y | η ≤ ‖y‖ ∧ ‖y‖ ≤ r}, ENNReal.ofReal (F.n b b 0 y) ≤
        ENNReal.ofReal (Real.sqrt (6*J*M*(P*Q))) := by
    let ψ := plateau η r
    have hψ : Mark t 0 ψ := plateau_mark hη hr (by linarith only [hr',hr,ht])
    have hsup (y) (hy : ψ y ≠ 0) : ψ y ≤ 1 ∧ ‖y‖ ≤ 2*r := ⟨plateau_le y,(plateau_support hη hr hy).2⟩
    have e₁ : ENNReal.ofReal P = armBall F K t (4*r) := ENNReal.ofReal_toReal hE
    have e₂ : ENNReal.ofReal Q = crossBall F K t (4*r) := ENNReal.ofReal_toReal hF
    have w₁ (R : ℝ) (hR : R ≤ 4*r) : ∫⁻ y in closedBall 0 R, ENNReal.ofReal (F.w B 0 y) ≤ ENNReal.ofReal P := by
      rw [e₁]
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans (armBall_mono hR)
      exact (h.w_le hB (S.leg le_rfl) zero_le_one hBt 0 y).trans_eq (one_mul _)
    have w₂ (R : ℝ) (hR : R ≤ 4*r) : ∫⁻ y in closedBall 0 R, ENNReal.ofReal (F.n B B 0 y) ≤ ENNReal.ofReal Q := by
      rw [e₂]
      exact lintegral_mono_set (closedBall_subset_closedBall hR)
    have hround : Round F t B P Q (2*r) ψ := ⟨hP,hQ,hψ,plateau_even,fun y hy => (hsup y hy).2,
      (mass_ball hsup _).trans (w₁ _ (by linarith only [hr])),(mass_ball hsup _).trans (w₂ _ (by linarith only [hr])),
      fun y hy => (mass_ball_at hsup _ (hsup y hy).2).trans (w₁ _ (by linarith only)),
      fun y hy => (mass_ball_at hsup _ (hsup y hy).2).trans (w₂ _ (by linarith only))⟩
    have hR := h.diagonal hB hb hb₀ hround zero_le_one (fun q hq => by
      have hq' : ‖q‖/t ≤ 2*r/t := div_le_div_of_nonneg_right hq ht.le
      have hq₂ : 2*r/t = 2*(r/t) := by ring
      have hq₄ : 4*r/t = 4*(r/t) := by ring
      refine ⟨((tower_leg S.compact S.inhabited S.clear ht (by linarith only [s₁,s₂])).move q).weaken
        (by linarith only [hq,hr',hr,ht]),?_⟩
      rw [one_smul]
      exact (tower_move ht q).trans (tower_mono (by linarith only [hq',s₃,hq₂,hq₄])))
      (by linarith only [hr',hr,ht]) hM hk
    have m₁ : mass ψ (F.w b 0) ≤ ENNReal.ofReal P := (mass_le fun y _ =>
      (h.w_le hb hB zero_le_one hbB 0 y).trans_eq (one_mul _)).trans hround.arm
    have m₂ : mass ψ (F.n b b 0) ≤ ENNReal.ofReal Q := (mass_le fun y _ =>
      (h.n_le hb hB zero_le_one hbB 0 y).trans_eq (by rw [one_pow,one_mul])).trans hround.cross
    have hS := h.split_le hb hb₀ hP hQ hP hQ hψ hψ m₁ m₂ m₁ m₂
    have hA := h.positive_A b 0 hb hb₀ h₀
    have hS' : (double ψ ψ (F.s b b 0)).toReal ≤ 4*M*(P*Q) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hS.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left (hk 0 (by rw [norm_zero]; positivity))
        (show 0 ≤ 2*(P*Q+P*Q) by positivity)
      linarith only [this]
    have hR' := ENNReal.toReal_le_of_le_ofReal (by positivity) hR
    have htime := S.timed b ψ hb hψ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR)
      (2*(mass ψ (F.n b b 0)).toReal/F.J b b 0)
    have hJb := S.full_le (s := 1/2+r/t) (by linarith only [s₃]) (by linarith only [s₁,s₂])
    have hJJ : F.J b b 0 ≤ J := by
      have hbt : b ≤ tower K t 1 := tower_mono (by linarith only [s₁,s₂])
      refine ((h.linear_J b 0 hb).mono hb (S.leg le_rfl) hbt).trans ?_
      rw [h.symm_J]
      exact (h.linear_J _ 0 (S.leg le_rfl)).mono hb (S.leg le_rfl) hbt
    set N := (mass ψ (F.n b b 0)).toReal with hN
    have hN' : N^2 ≤ 6*J*M*(P*Q) := by
      have e : (2*N/F.J b b 0)^2*F.J b b 0-4*(2*N/F.J b b 0)*N = -(4*N^2/F.J b b 0) := by field_simp; ring
      rw [e] at htime
      have k₁ : 4*N^2/F.J b b 0 ≤ 24*M*(P*Q) := by linarith only [htime,hS',hR',show 4*M*1^3*(P*Q) = 4*M*(P*Q) by ring]
      rw [div_le_iff₀ hJb] at k₁
      have k₂ := mul_le_mul_of_nonneg_left hJJ (show 0 ≤ 24*M*(P*Q) by positivity)
      linarith only [k₁,k₂]
    have hfin : mass ψ (F.n b b 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top m₂
    refine le_trans ?_ ((ENNReal.ofReal_toReal hfin).ge.trans (ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hN')))
    have hms : MeasurableSet {y : Point 2 | η ≤ ‖y‖ ∧ ‖y‖ ≤ r} :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
    rw [← lintegral_indicator hms]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ {y : Point 2 | η ≤ ‖y‖ ∧ ‖y‖ ≤ r}
    · rw [indicator_of_mem hy,show ψ y = 1 from plateau_one hη hr hy.1 hy.2,ENNReal.ofReal_one,one_mul]
    · rw [indicator_of_notMem hy]; exact zero_le
  have hfinal := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (ball_le hr key)
  calc _ ≤ Real.sqrt (6*J*M*(P*Q))^2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hfinal 2
    _ = _ := Real.sq_sqrt (by positivity)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
