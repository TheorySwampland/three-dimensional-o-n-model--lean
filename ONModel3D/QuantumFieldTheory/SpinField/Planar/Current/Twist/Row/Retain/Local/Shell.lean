module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Spread

/-! A bound on two marked readings suffices for the shell estimate
on a sequence of arbitrary media. It is used only for two common
marks and the transported legs in a compact cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter Set QFTInfra.Foundation NonGaussian Metric
open Long.Cone Long.Cone.Order Long.Cone.State
open Long.Cone.Local hiding twice_upper shells_bound
open Bridge.Chain
open Bridge.Chain.Local (World Leg Forked limitField double magnet move plateau belt lawful field_n_measurable)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t ρ ρ₀ ρ₁ : ℝ}
  {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {κ h : Space → ℝ} {N : ℕ → Medium}

/-- Comparison with the limiting field on all separated windows.
The medium may have arbitrary vertices outside the test windows. -/
def Paired (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ)
    (𝒰 : Ultrafilter ℕ) (N : ℕ → Medium) (ρ₁ ρ : ℝ) : Prop :=
  ∀ {κ f φ ψ B : Space → ℝ} {R t : ℝ},
    Window κ ρ → Window f ρ → Window φ ρ₁ → Window ψ ρ₁ → ρ₁ < ρ → ρ₁ < t →
    Base B R → Leg t (flatten B) → ρ ≤ R →
    Below 𝒰 (fun i => (N i).read ((N i).spot κ) [φ,ψ] f)
      fun _ => double (flatten (trade (clean (green ν v)) B κ φ))
        (flatten (trade (clean (green ν v)) B f ψ))
        ((limitField ν 𝒰 v t).n (flatten B) (flatten B))

/-- The limit bound of the second moment for a focused window at a small scale. -/
theorem twice_upper (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 < α)
    (hpairs : Paired ν v 𝒰 N ρ₁ ρ)
    (hκ : Window κ ρ) (hh : Window h ρ₀) (hρn : 0 ≤ ρ₀) (hρ₀ : ρ₀ < ρ₁) (hρ₁ : ρ₁ < ρ) (ht : 0 < t) (htρ : ρ₁ < t) {b : Point 2 → ℝ} (hb : Continuous b) (hb₀ : 0 ≤ b)
    (hbs : ∀ q, b q ≠ 0 → q ∈ belt t (64*t)) (hbn : b ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ Ψ, Window Ψ δ₁ →
      (∃ r : ℝ, 0 < r ∧ ∀ x, Ψ x ≠ 0 → r ≤ ‖x‖) →
        2*double (flatten Ψ) (fun y => flatten Ψ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤ ENNReal.ofReal (α^2*magnet ν 𝒰 v b 0^2+ε₀) →
          Below 𝒰 (fun i => 2*twice (N i) ((N i).spot κ) Ψ h)
            fun _ => ENNReal.ofReal (α^2*(∫ x, h x*pot (clean (green ν v)) κ x)+ε) := by
  classical
  have hη := W.pos
  have hη' := W.small
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  -- the distant leg
  have hbt : Leg t b := ⟨hb,hb₀,HasCompactSupport.intro Bridge.Chain.Local.belt_compact fun q hq => by by_contra h; exact hq (hbs q h),
    fun q hq => by have := (hbs q hq).1; linarith only [this,ht]⟩
  let B : Space → ℝ := lifted b
  have eB : flatten B = b := rfl
  let R₀ := 2*(16*(64*t))
  have hBw : Window B R₀ := lifted_window hb hb₀ fun y hy => (hbs y hy).2
  have hB : Base B R₀ := by
    refine ⟨hBw,hBw.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (Order.Window.compact hBw) hBw.nonneg (x := ?_) ?_⟩
    · exact WithLp.toLp 2 (Function.ne_iff.mp hbn).choose
    · exact (Function.ne_iff.mp hbn).choose_spec
  let A := magnet ν 𝒰 v b 0
  have hA : 0 < A := (magnet_near W ht hbt hbn one_pos).1
  have hBA : pot G B 0 = A := by
    rw [pot_clean hj hη hη' h𝒰]
    rfl
  have cB := hG.pot_continuous hBw.continuous (Order.Window.compact hBw)
  have cκ := hG.pot_continuous hκ.continuous (Order.Window.compact hκ)
  let I := ∫ x, h x*pot G κ x
  let m := ∫ x, h x
  have hm : 0 ≤ m := integral_nonneg hh.nonneg
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hh.nonneg x) (hG.pot_nonneg hκ.nonneg x)
  obtain ⟨s,hs,hs',hsε⟩ := small_parameter (I := I) (m := m) (V := α^2*A^2) hA hε
  have hsV : I/A^2*(α^2*A^2)+ε = α^2*I+ε := by field_simp
  rw [hsV] at hsε
  have h1s : 0 < 1-s := by linarith only [hs']
  -- the scale of the focused window
  obtain ⟨r₁,hr₁,k₁⟩ := Metric.continuousAt_iff.mp cB.continuousAt (s*A) (by positivity)
  have hBnear (x : Space) (hx : ‖x‖ < r₁) : A*(1-s) ≤ pot G B x := by
    have := k₁ (x := x) (by rwa [dist_zero_right])
    rw [Real.dist_eq,hBA] at this
    linarith only [(abs_lt.mp this).1]
  have huc := (isCompact_closedBall (0:Space) (ρ+1)).uniformContinuousOn_of_continuous cκ.continuousOn
  obtain ⟨r₂,hr₂,k₂⟩ := Metric.uniformContinuousOn_iff.mp huc s hs
  have hκnear (x y : Space) (hx : ‖x‖ ≤ ρ+1) (hy : ‖y‖ ≤ ρ+1) (hxy : ‖x-y‖ < r₂) : pot G κ x ≤ pot G κ y+s := by
    have := k₂ x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at this
    linarith only [(abs_lt.mp this).2]
  let δ₁ := min (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))
  have hδ₁ : 0 < δ₁ := by
    have : 0 < ρ₁-ρ₀ := sub_pos.mpr hρ₀
    have : 0 < t-ρ₁ := sub_pos.mpr htρ
    positivity
  have d₁ : 9*δ₁ ≤ r₁ := by linarith only [min_le_left (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))]
  have d₂ : 9*δ₁ ≤ r₂ := by
    linarith only [(min_le_right (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))).trans (min_le_left _ _)]
  have d₃ : 9*δ₁ ≤ ρ₁-ρ₀ := by
    linarith only [(min_le_right (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))).trans ((min_le_right _ _).trans (min_le_left _ _))]
  have d₄ : 9*δ₁ ≤ t-ρ₁ := by
    linarith only [(min_le_right (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))]
  have d₅ : 9*δ₁ ≤ 1 := by
    linarith only [(min_le_right (r₁/9) (min (r₂/9) (min ((ρ₁-ρ₀)/9) (min ((t-ρ₁)/9) (1/9))))).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))]
  refine ⟨δ₁,hδ₁,s,hs,fun Ψ hΨ hΨr hdouble => ?_⟩
  obtain ⟨r₀,hr₀,hΨr⟩ := hΨr
  -- an annular window which dominates the marks
  let X : Point 2 → ℝ := plateau (r₀/4) (2*δ₁)
  have hX₀ : ∀ y, 0 ≤ X y := Bridge.Chain.Local.plateau_nonneg
  have hXs (x : Space) (hx : X x.ofLp ≠ 0) : r₀/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 8*δ₁ := by
    obtain ⟨h₁,h₂⟩ := Bridge.Chain.Local.plateau_support (by positivity) (by positivity) hx
    have h₃ := flat_le x
    have h₄ := le_flat x
    exact ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
  have hX1 (x : Space) (h₁ : r₀/2 ≤ ‖x‖) (h₂ : ‖x‖ ≤ 2*δ₁) : X x.ofLp = 1 := by
    have h₃ := flat_le x
    have h₄ := le_flat x
    exact Bridge.Chain.Local.plateau_one (by positivity) (by positivity) (by linarith only [h₁,h₄]) (h₃.trans h₂)
  obtain ⟨S₁,hS₁,s₁⟩ := Order.Window.bounded hΨ
  obtain ⟨S₂,hS₂,s₂⟩ := hG.away (r₀/8) (8*δ₁) (by positivity)
  let Z := S₁+S₂
  have hZ : 0 < Z := by positivity
  let H := (limitField ν 𝒰 v t).n b b
  have hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2 := field_n_measurable W hbt hbt
  have hXspread : Bridge.Chain.Local.Spread (4*δ₁) X := ⟨Bridge.Chain.Local.plateau_continuous,hX₀,fun y hy => by
    have := (Bridge.Chain.Local.plateau_support (by positivity) (by positivity) hy).2
    linarith only [this]⟩
  have hXfin : double X X H ≠ ⊤ := Bridge.Chain.Local.cross_finite W hXspread hXspread hbt (by linarith only [d₄,hρ₀,hδ₁,hρn])
  let K := Z^2+(2*Z+1)*(Z+1)
  have hK : 0 < K := by positivity
  let Y := (double X X H).toReal+1
  have hY : 0 < Y := by positivity
  let ω := min 1 (s/(2*K*Y))
  have hω : 0 < ω := by positivity
  have hω₁ : ω ≤ 1 := min_le_left _ _
  have hωK : ω*K*Y ≤ s/2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (s/(2*K*Y))) (show 0 ≤ K*Y by positivity)
    rw [← mul_assoc] at this
    refine this.trans_eq ?_
    field_simp
  let Φ (x : Space) : ℝ := Ψ x+ω*X x.ofLp
  have hΦ₀ (x : Space) : 0 ≤ Φ x := add_nonneg (hΨ.nonneg x) (mul_nonneg hω.le (hX₀ _))
  have hΨX (x : Space) (hx : Ψ x ≠ 0) : X x.ofLp = 1 := hX1 x (by linarith only [hΨr x hx,hr₀]) (by
    by_contra hn
    exact hx (hΨ.outside x (by linarith only [not_le.mp hn,hδ₁])))
  have hΦs (x : Space) (hx : Φ x ≠ 0) : r₀/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 8*δ₁ := by
    refine hXs x fun h => hx ?_
    have : Ψ x = 0 := by
      by_contra hn
      rw [hΨX x hn] at h
      exact one_ne_zero h
    simp only [Φ,this,h,mul_zero,add_zero]
  have hΦw : Window Φ (8*δ₁) := ⟨hΨ.continuous.add (continuous_const.mul (Bridge.Chain.Local.plateau_continuous.comp (PiLp.continuous_ofLp 2 _))),hΦ₀,
    fun x hx => by by_contra hn; exact absurd (hΦs x hn).2 (not_le.mpr hx)⟩
  -- the enlarged window costs little
  have hcost : 2*double (flatten Φ) (fun y => flatten Φ y*(core ν v y+ω)) H ≤ ENNReal.ofReal (α^2*A^2+2*s) := by
    have hc := core_measurable hj hη hη'
    have hc₀ := core_nonneg hj hη hη'
    have h₁ := double_error (φ' := flatten Φ) (ψ' := fun y => flatten Φ y*(core ν v y+ω)) (φ := flatten Ψ) (ψ := fun y => flatten Ψ y*core ν v y)
      (χ := X) (H := H) (c := ω*K) (fun y => hΦ₀ _) (fun y => hΨ.nonneg _) hX₀ (flatten_continuous hΨ).measurable
      ((flatten_continuous hΨ).measurable.mul hc) hH (fun y => mul_nonneg (hΨ.nonneg _) (hc₀ y)) (by positivity) fun P Q => by
        have a₁ : flatten Ψ P ≤ Z*X P := by
          by_cases h : flatten Ψ P = 0
          · rw [h]; exact mul_nonneg hZ.le (hX₀ P)
          · have e : X P = 1 := hΨX (WithLp.toLp 2 P) h
            rw [e,mul_one]
            exact (s₁ _).trans (le_add_of_nonneg_right hS₂.le)
        have a₂ : flatten Ψ Q ≤ Z*X Q := by
          by_cases h : flatten Ψ Q = 0
          · rw [h]; exact mul_nonneg hZ.le (hX₀ Q)
          · have e : X Q = 1 := hΨX (WithLp.toLp 2 Q) h
            rw [e,mul_one]
            exact (s₁ _).trans (le_add_of_nonneg_right hS₂.le)
        change (flatten Ψ P+ω*X P)*((flatten Ψ Q+ω*X Q)*(core ν v Q+ω)) ≤ flatten Ψ P*(flatten Ψ Q*core ν v Q)+ω*K*(X P*X Q)
        have b₁ : 0 ≤ flatten Ψ P := hΨ.nonneg _
        have b₂ : 0 ≤ flatten Ψ Q := hΨ.nonneg _
        have x₁ := hX₀ P
        have x₂ := hX₀ Q
        by_cases hQ' : X Q = 0
        · have : flatten Ψ Q = 0 := le_antisymm (by rw [hQ',mul_zero] at a₂; exact a₂) b₂
          rw [hQ',this]
          simp
        have c₁ : core ν v Q ≤ Z := by
          have h₂ := hXs (WithLp.toLp 2 Q) hQ'
          exact (s₂ _ h₂.1 h₂.2).trans (le_add_of_nonneg_left hS₁.le)
        have c₂ := hc₀ Q
        have e : (flatten Ψ P+ω*X P)*((flatten Ψ Q+ω*X Q)*(core ν v Q+ω)) = flatten Ψ P*(flatten Ψ Q*core ν v Q)+
            ω*(flatten Ψ P*flatten Ψ Q+(flatten Ψ P*X Q+X P*flatten Ψ Q+ω*(X P*X Q))*(core ν v Q+ω)) := by ring
        rw [e,mul_assoc ω K]
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hω.le) _
        have p₁ : flatten Ψ P*flatten Ψ Q ≤ Z*X P*(Z*X Q) := mul_le_mul a₁ a₂ b₂ (by positivity)
        have p₂ : flatten Ψ P*X Q ≤ Z*X P*X Q := mul_le_mul_of_nonneg_right a₁ x₂
        have p₃ : X P*flatten Ψ Q ≤ X P*(Z*X Q) := mul_le_mul_of_nonneg_left a₂ x₁
        have p₄ : ω*(X P*X Q) ≤ 1*(X P*X Q) := mul_le_mul_of_nonneg_right hω₁ (mul_nonneg x₁ x₂)
        have p₅ : (flatten Ψ P*X Q+X P*flatten Ψ Q+ω*(X P*X Q))*(core ν v Q+ω) ≤ ((2*Z+1)*(X P*X Q))*(Z+1) :=
          mul_le_mul (by linarith only [p₂,p₃,p₄]) (by linarith only [c₁,hω₁]) (by positivity) (by positivity)
        refine (add_le_add p₁ p₅).trans_eq ?_
        simp only [K]
        ring
    have h₂ : ENNReal.ofReal (ω*K)*double X X H ≤ ENNReal.ofReal (s/2) := by
      rw [← ENNReal.ofReal_toReal hXfin,← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hωK)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    refine (mul_le_mul_right (h₁.trans (add_le_add_right h₂ _)) 2).trans ?_
    rw [mul_add]
    refine (add_le_add_left hdouble _).trans ?_
    rw [h2,← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the size of the cells of the terminal window
  obtain ⟨d₀,hd₀,u₁⟩ := Order.Window.uniform hΨ hω
  have hGc : ContinuousOn G (closedBall (0:Space) (9*δ₁) ∩ {x | r₀/16 ≤ ‖x‖}) := by
    have h := (Full.core_green hj hη hη' one_pos).continuous
    refine (h.mono fun x hx hx₀ => ?_).congr fun x hx => ?_
    · have := hx.2
      change r₀/16 ≤ ‖x‖ at this
      rw [show x = 0 from hx₀,norm_zero] at this
      linarith only [this,hr₀]
    · have hx₀ : x ≠ 0 := fun h => by
        have := hx.2
        change r₀/16 ≤ ‖x‖ at this
        rw [h,norm_zero] at this
        linarith only [this,hr₀]
      rw [Full.punch_of_ne hx₀,potential,one_mul]
      exact clean_eq hx₀
  have hGu := ((isCompact_closedBall (0:Space) (9*δ₁)).inter_right (isClosed_le continuous_const continuous_norm)).uniformContinuousOn_of_continuous hGc
  obtain ⟨d₆,hd₆,u₂⟩ := Metric.uniformContinuousOn_iff.mp hGu ω hω
  let d := min (d₀/2) (min (d₆/2) (min (r₀/16) δ₁))
  have hd : 0 < d := by positivity
  have e₁ : d < d₀ := (min_le_left _ _).trans_lt (by linarith only [hd₀])
  have e₂ : d < d₆ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith only [hd₆])
  have e₃ : d ≤ r₀/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₄ : d ≤ δ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T,χ,hχ,hsum,hdiam⟩ := exists_cells hρ₀ hd
  have hχh (x : Space) : h x*∑ p ∈ T, χ p x = h x := by
    rw [hsum]
    by_cases hx : ‖x‖ ≤ ρ₀
    · rw [cut_one hρ₀ hx,mul_one]
    · rw [hh.outside x (not_le.mp hx),zero_mul]
  let g (p x : Space) : ℝ := h x*χ p x
  have hg (p : Space) (hp : p ∈ T) : Window (g p) ρ₀ := Order.Window.mul hh (hχ p hp).continuous (hχ p hp).nonneg
  have hgs (p : Space) (hp : p ∈ T) (x : Space) (hx : g p x ≠ 0) : ‖x-p‖ < d ∧ ‖x‖ ≤ ρ₀ :=
    ⟨hdiam p hp x (right_ne_zero_of_mul hx),by by_contra hn; exact left_ne_zero_of_mul hx (hh.outside x (not_le.mp hn))⟩
  have hsplit := fun i => twice_cells (N i) ((N i).spot κ) (T := T) (χ := χ) (Ψ := Ψ) (Φ := Φ) (h := h) (fun p hp x => (hχ p hp).nonneg x) hh.nonneg hχh
    fun p hp c y hc => by
      have h₁ := (hgs p hp c hc).1
      have e : (y-c)-(y-p) = p-c := by abel
      by_cases hy : Ψ (y-c) = 0
      · rw [hy]; exact hΦ₀ _
      have h₂ := hΨr _ hy
      have h₃ : ‖y-c‖ ≤ δ₁ := by by_contra hn; exact hy (hΨ.outside _ (not_le.mp hn))
      have h₄ : ‖p-c‖ < d := by rwa [norm_sub_rev]
      have h₅ := norm_sub_norm_le (y-c) (y-p)
      have h₆ := norm_sub_norm_le (y-p) (y-c)
      rw [norm_sub_rev (y-p),e] at h₆
      rw [e] at h₅
      have h₇ := hX1 (y-p) (by linarith only [h₂,h₅,h₄,e₃,hr₀]) (by linarith only [h₃,h₆,h₄,e₄])
      have h₈ := u₁ (y-c) (y-p) (by rw [e]; exact h₄.trans e₁)
      change Ψ (y-c) ≤ Ψ (y-p)+ω*X (y-p).ofLp
      rw [h₇,mul_one]
      linarith only [(abs_le.mp h₈).2]
  let a := A*(1-s)
  have ha : 0 < a := by positivity
  let mp (p : Space) : ℝ := ∫ x, g p x
  have hmp (p : Space) (hp : p ∈ T) : 0 ≤ mp p := integral_nonneg (hg p hp).nonneg
  let c (p : Space) : ℝ := (pot G κ p+s)/a*(mp p/a)
  have hcell (p : Space) (hp : p ∈ T) : Below 𝒰 (fun i => (N i).read ((N i).spot κ) [fun x => Φ (x-p),fun x => Φ (x-p)] (g p))
      fun _ => ENNReal.ofReal (c p)*double (flatten Φ) (fun y => flatten Φ y*(core ν v y+ω)) H := by
    by_cases hz : ∀ x, g p x = 0
    · refine .of_le (.of_forall fun i => ?_)
      have : (N i).read ((N i).spot κ) [fun x => Φ (x-p),fun x => Φ (x-p)] (g p) = 0 := by
        have hr : (N i).raw (g p) = fun _ => 0 := funext fun x => by
          change ENNReal.ofReal (g p _) = 0
          rw [hz,ENNReal.ofReal_zero]
        rw [read_quad,hr]
        simp [quad]
      rw [this]
      exact zero_le
    obtain ⟨x₀,hx₀⟩ := not_forall.mp hz
    obtain ⟨n₁,n₂⟩ := hgs p hp x₀ hx₀
    have n₃ : ‖p‖ < ρ₀+d := by
      have := norm_sub_norm_le p x₀
      rw [norm_sub_rev] at this
      linarith only [this,n₁,n₂]
    have hρp : 0 ≤ ρ₀ := (norm_nonneg _).trans n₂
    have wΦ : Window (fun x => Φ (x-p)) ρ₁ := window_moved hΦw p (by linarith only [n₃,d₃,e₄])
    let Bp (x : Space) : ℝ := B (x-p)
    have hBp : Base Bp (R₀+ρ) := base_moved hB p (by linarith only [n₃,e₄,d₃,hρ₁,hδ₁])
    have hBpt : Leg t (flatten Bp) := by
      refine ⟨hb.comp (continuous_id.sub continuous_const),fun X => hb₀ (X-p.ofLp),?_,fun X hX => ?_⟩
      · refine HasCompactSupport.intro (isCompact_closedBall (0:Point 2) (R₀+ρ)) fun X hX => ?_
        have h₁ : R₀+ρ < ‖X‖ := by simpa using hX
        exact hBp.window.outside _ (h₁.trans_le (flat_le (WithLp.toLp 2 X)))
      · have h₁ := (hbs (X-p.ofLp) hX).1
        have h₂ := norm_sub_le X p.ofLp
        have h₃ := flat_le p
        linarith only [h₁,h₂,h₃,n₃,e₄,d₃,htρ,ht,hδ₁]
    have hup := hpairs hκ (Order.Window.mono (hg p hp) (hρ₀.le.trans hρ₁.le)) wΦ wΦ hρ₁ htρ
      hBp hBpt (by have : 0 ≤ R₀ := by positivity
                   linarith only [this])
    refine hup.trans (.of_le (.of_forall fun _ => ?_))
    refine cell_double (R := ρ) W hG ht hB hbt hBpt hΦ₀ hκ (Order.Window.mono (hg p hp) (hρ₀.le.trans hρ₁.le)) ha
      (add_nonneg (hG.pot_nonneg hκ.nonneg _) hs.le) (hmp p hp) hω.le (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · exact hBnear x (by linarith only [(hΦs x hx).2,d₁,hδ₁])
    · have h₁ := (hΦs x hx).2
      refine hκnear _ _ ?_ ?_ ?_
      · exact (norm_add_le _ _).trans (by linarith only [h₁,n₃,e₄,d₃,hρ₁,hδ₁])
      · linarith only [n₃,e₄,d₃,hρ₁,hδ₁]
      · rw [add_sub_cancel_right]
        linarith only [h₁,d₂,hδ₁]
    · have h₁ := hΦs x hx
      refine pot_cell (d := d) hG (hg p hp) (fun y hy => by rw [norm_sub_rev]; exact (hgs p hp y hy).1) fun e' he' => ?_
      have h₂ := norm_sub_norm_le x (-e')
      rw [norm_neg,sub_neg_eq_add] at h₂
      have h₃ := u₂ (x+e') ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by linarith only [h₁.2,he',e₄])),
        by change r₀/16 ≤ ‖x+e'‖; linarith only [h₁.1,h₂,he',e₃]⟩ x ⟨mem_closedBall_zero_iff.mpr (by linarith only [h₁.2,hδ₁]),
          by change r₀/16 ≤ ‖x‖; linarith only [h₁.1,hr₀]⟩ (by rw [dist_eq_norm,add_sub_cancel_left]; exact he'.trans e₂)
      rw [Real.dist_eq] at h₃
      linarith only [(abs_lt.mp h₃).2]
    · have h₁ := (hΦs x hx).2
      exact ⟨(flat_le x).trans_lt (by linarith only [h₁,d₄,hρp,hρ₀,hδ₁]),
        (flat_le (x+p)).trans_lt ((norm_add_le _ _).trans_lt (by linarith only [h₁,n₃,e₄,d₃,htρ,hδ₁]))⟩
  have hall : Below 𝒰 (fun i => 2*twice (N i) ((N i).spot κ) Ψ h)
      fun _ => 2*∑ p ∈ T, ENNReal.ofReal (c p)*double (flatten Φ) (fun y => flatten Φ y*(core ν v y+ω)) H :=
    ((Below.of_le (.of_forall hsplit)).trans (.sum T hcell)).const_mul (by norm_num)
  refine hall.trans (.of_le (.of_forall fun _ => ?_))
  rw [← Finset.sum_mul,mul_left_comm]
  refine (mul_le_mul_right hcost _).trans ?_
  have hc₀ (p : Space) (hp : p ∈ T) : 0 ≤ c p :=
    mul_nonneg (div_nonneg (add_nonneg (hG.pot_nonneg hκ.nonneg _) hs.le) ha.le) (div_nonneg (hmp p hp) ha.le)
  rw [← ENNReal.ofReal_sum_of_nonneg hc₀,← ENNReal.ofReal_mul (Finset.sum_nonneg hc₀)]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ α^2*I+ε
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsε
  -- the sum over the cells
  have hint : ∑ p ∈ T, (pot G κ p+s)*mp p ≤ I+2*s*m := by
    have h₁ (p : Space) (hp : p ∈ T) : (pot G κ p+s)*mp p ≤ ∫ x, (pot G κ x+2*s)*g p x := by
      rw [← integral_const_mul]
      have wi := hg p hp
      refine integral_mono ((Order.Window.integrable wi).const_mul _) ?_ fun x => ?_
      · have hw := Order.Window.mul wi (cκ.add (continuous_const (y := 2*s))) fun x => add_nonneg (hG.pot_nonneg hκ.nonneg x) (by positivity)
        exact (Order.Window.integrable hw).congr (.of_forall fun x => mul_comm ..)
      · by_cases hx : g p x = 0
        · simp only [hx,mul_zero,le_refl]
        refine mul_le_mul_of_nonneg_right ?_ (wi.nonneg x)
        obtain ⟨n₁,n₂⟩ := hgs p hp x hx
        have n₃ := norm_sub_norm_le p x
        rw [norm_sub_rev] at n₃
        have := hκnear p x (by linarith only [n₁,n₂,n₃,e₄,d₅,hρ₀,hρ₁,hδ₁]) (by linarith only [n₂,hρ₀,hρ₁]) (by
          rw [norm_sub_rev]; linarith only [n₁,e₄,d₂,hδ₁])
        linarith only [this]
    refine (Finset.sum_le_sum h₁).trans_eq ?_
    have w₁ (p : Space) (hp : p ∈ T) : Integrable fun x => (pot G κ x+2*s)*g p x := by
      have hw := Order.Window.mul (hg p hp) (cκ.add (continuous_const (y := 2*s))) fun x => add_nonneg (hG.pot_nonneg hκ.nonneg x) (by positivity)
      exact (Order.Window.integrable hw).congr (.of_forall fun x => mul_comm ..)
    rw [← integral_finsetSum _ w₁]
    have e : (fun x => ∑ p ∈ T, (pot G κ x+2*s)*g p x) = fun x => h x*pot G κ x+2*s*h x := by
      funext x
      rw [← Finset.mul_sum]
      have : ∑ p ∈ T, g p x = h x := by simp only [g]; rw [← Finset.mul_sum,hχh]
      rw [this]
      ring
    rw [e,integral_add (Order.Window.integrable (Order.Window.mul hh cκ (hG.pot_nonneg hκ.nonneg))) ((Order.Window.integrable hh).const_mul _),
      integral_const_mul]
  have e : ∑ p ∈ T, c p = (∑ p ∈ T, (pot G κ p+s)*mp p)/(A*(1-s))^2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c,a]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hint (by positivity)

/-- The time around the terminal site is close to the constant in mean square. -/
theorem shells_bound (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 < α)
    (hT : Forked ν 𝒰 v α) (hρn : 0 ≤ ρ₀) (hρ : ρ₀ < ρ) :
    ∃ C₀ : ℝ, ∀ (N : ℕ → Medium),
      (∀ ρ₁, ρ₁ < ρ → Paired ν v 𝒰 N ρ₁ ρ) →
      Flat 𝒰 N (clean (green ν v)) α ρ →
      (∀ κ, Window κ ρ → Start 𝒰 N ρ fun i => (N i).spot κ) →
        Shells 𝒰 N (clean (green ν v)) C₀ α ρ₀ ρ := by
  have hη := W.pos
  have hη' := W.small
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  let ρ₁ := (ρ₀+ρ)/2
  have hρ₀ : ρ₀ < ρ₁ := by simp only [ρ₁]; linarith only [hρ]
  have hρ₁ : ρ₁ < ρ := by simp only [ρ₁]; linarith only [hρ]
  let t := ρ₁+1
  have ht : 0 < t := by simp only [t]; linarith only [hρ₀,hρn]
  obtain ⟨b,hb,hb₀,hbs,hbn⟩ := exists_distant ht
  obtain ⟨C₀,_,hfocus⟩ := exists_focus W hj h𝒰 hT hα ht hb hb₀ hbs hbn
  refine ⟨C₀,fun N hsp FM SM κ h hκ hh δ hδ ε hε => ?_⟩
  obtain ⟨e,he,hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε ht,(ENNReal.ofReal_toReal ht).le⟩
  have hhρ := Order.Window.mono hh hρ.le
  obtain ⟨κ₀,hκ₀⟩ := exists_base (hρn.trans_lt hρ)
  let I := ∫ x, h x*pot G κ x
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hh.nonneg x) (hG.pot_nonneg hκ.nonneg x)
  let w := ratio G κ₀ (cut ρ₁ ρ)
  have hw : Window w ρ := hκ₀.ratio_window hG (cut_window hρ₁)
  let Λ := ∫ x, w x*(α*pot G κ x*pot G κ₀ x)
  have hΛ : 0 ≤ Λ := integral_nonneg fun x => mul_nonneg (hw.nonneg x) (mul_nonneg (mul_nonneg hα.le (hG.pot_nonneg hκ.nonneg x)) (hG.pot_nonneg hκ₀.window.nonneg x))
  -- the tolerances
  let θ := e/(8*(1+α+α^2))
  have hθ : 0 < θ := by positivity
  have hθe : (1+α+α^2)*(8*θ) = e := by simp only [θ]; field_simp
  let e₁ := θ/(2*(Λ+1))
  have he₁ : 0 < e₁ := by positivity
  have he₁Λ : 2*e₁*(Λ+1) = θ := by simp only [e₁]; field_simp
  obtain ⟨δ',hδ',hδs,ho⟩ := fine_scale hh hρ₀ he₁
  obtain ⟨δ₁,hδ₁,ε₀,hε₀,hupper⟩ := twice_upper hj h𝒰 W hα (hsp ρ₁ hρ₁) hκ hh hρn hρ₀ hρ₁ ht (by simp only [t]; linarith only)
    hb hb₀ hbs hbn hθ
  let δ₂ := min δ (min δ' δ₁)
  have hδ₂ : 0 < δ₂ := lt_min hδ (lt_min hδ' hδ₁)
  obtain ⟨Ψ,hΨ,hΨr,hΨd⟩ := hfocus δ₂ hδ₂ ε₀ hε₀
  have shrink {δ₃ : ℝ} (hd : δ₂ ≤ δ₃) : Focus G C₀ Ψ δ₃ := ⟨Order.Window.mono hΨ.window hd,hΨ.unit,hΨ.cap⟩
  refine ⟨Ψ,shrink (min_le_left _ _),?_⟩
  have m₂ := hupper Ψ (Order.Window.mono hΨ.window ((min_le_right _ _).trans (min_le_right _ _))) hΨr hΨd
  have hδ₂' : δ₂ ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
  -- the first moment
  have m₁ := ((SM κ hκ).last FM hG hα.le hκ₀ (l := []) (fun _ h => absurd h List.not_mem_nil) hh hδs hρ₁ (shrink hδ₂') he₁ ho
    (L := fun _ => []) fun i => .refl (N i) []).2
  have hrw : Window (ratio G κ₀ h) ρ := hκ₀.ratio_window hG hhρ
  have l₁ := flat_mark FM hG hα.le hκ hrw hκ₀.window
  have eI : ∫ x, ratio G κ₀ h x*(α*pot G κ x*pot G κ₀ x) = α*I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := (hκ₀.pot_pos hG x).ne'
    change h x/pot G κ₀ x*(α*pot G κ x*pot G κ₀ x) = α*(h x*pot G κ x)
    field_simp
  rw [eI] at l₁
  have l₂ := flat_mark FM hG hα.le hκ hw hκ₀.window
  have m₀ : Below 𝒰 (fun i => (N i).read ((N i).spot κ) [] h) fun _ => ENNReal.ofReal I := by
    have h₁ := FM.plain hG hκ hhρ
    rw [pot_adjoint FM hG hκ hhρ] at h₁
    exact .of_tendsto h₁ tendsto_const_nhds ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top le_rfl
  have low : Below 𝒰 (fun _ => ENNReal.ofReal (α*I)) fun i => (N i).read ((N i).spot κ) [ratio G κ₀ h] κ₀ :=
    .of_tendsto tendsto_const_nhds l₁ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top le_rfl
  have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hlt : ENNReal.ofReal Λ < ENNReal.ofReal (Λ+1) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one Λ)
  filter_upwards [m₂ _ hθ',m₁ _ hθ',m₀ _ hθ',low _ hθ',l₂.eventually (gt_mem_nhds hlt)] with i i₁ i₂ i₃ i₄ i₅
  refine le_trans ?_ hee
  let a := ENNReal.ofReal α
  have id := spread_moment (N i) ((N i).spot κ) Ψ h (a := a) ENNReal.ofReal_ne_top
  let P := (N i).pin ((N i).spot κ) [] Ψ [] h
  have hP : ENNReal.ofReal (α*I) ≤ P+ENNReal.ofReal (3*θ) := by
    have h₁ : ENNReal.ofReal (2*e₁)*(N i).read ((N i).spot κ) [w] κ₀ ≤ ENNReal.ofReal θ := by
      refine (mul_le_mul_right i₅.le _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),he₁Λ]
    refine i₄.trans ((add_le_add_left i₂ _).trans ?_)
    refine (add_le_add_left (add_le_add_left (add_le_add_right h₁ _) _) _).trans_eq ?_
    rw [add_assoc,add_assoc,← ENNReal.ofReal_add hθ.le hθ.le,← ENNReal.ofReal_add hθ.le (by positivity)]
    congr 2
    ring
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have e2 : 2*a = ENNReal.ofReal (2*α) := by rw [h2,ENNReal.ofReal_mul zero_le_two]
  have ea : a*a = ENNReal.ofReal (α^2) := by rw [← ENNReal.ofReal_mul hα.le,sq]
  have key : (N i).spread ((N i).spot κ) Ψ h a+ENNReal.ofReal (2*α^2*I) ≤ ENNReal.ofReal e+ENNReal.ofReal (2*α^2*I) := by
    have k₁ : ENNReal.ofReal (2*α^2*I) ≤ 2*a*P+ENNReal.ofReal (6*α*θ) := by
      have := mul_le_mul_right hP (2*a)
      rw [mul_add,e2,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← e2] at this
      refine (le_of_eq (by congr 1; ring)).trans (this.trans (le_of_eq (by congr 2; ring)))
    refine (add_le_add_right k₁ _).trans ?_
    rw [← add_assoc,id]
    have k₂ : a*a*(N i).read ((N i).spot κ) [] h ≤ ENNReal.ofReal (α^2*(I+θ)) := by
      rw [ea,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hI hθ.le]
      exact mul_le_mul_right i₃ _
    refine (add_le_add_left (add_le_add i₁ k₂) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hθ.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add he.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change α^2*I+θ+θ+α^2*(I+θ)+6*α*θ ≤ e+2*α^2*I
    have p₁ : 0 ≤ α*θ := by positivity
    have p₂ : 0 ≤ α^2*θ := by positivity
    have p₃ : e = 8*θ+8*(α*θ)+8*(α^2*θ) := by rw [← hθe]; ring
    linarith only [p₁,p₂,p₃,hθ]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp key

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
