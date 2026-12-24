module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Double
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Double

/-! The mean square of the time around the terminal site. The moving windows are replaced by fixed ones on small cells of the terminal window, and the legs are placed around each cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg Forked limitField double magnet move plateau belt lawful field_n_measurable)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t d ω ρ ρ₀ ρ₁ R : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {S : ℕ → Arrival}
  {G B κ f h Ψ Φ : Space → ℝ} {q x : Space}


theorem pot_moved (G f : Space → ℝ) (q x : Space) : pot G (fun z => f (z-q)) x = pot G f (x-q) := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure Space)) (fun z => G (x-q-z)*f z) q
  rw [pot,pot,← h]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change G (x-z)*f (z-q) = G (x-q-(z-q))*f (z-q)
  rw [sub_sub_sub_cancel_right]

theorem window_moved (h : Window f ρ) (q : Space) (hq : ‖q‖+ρ ≤ R) : Window (fun z => f (z-q)) R :=
  ⟨h.continuous.comp (continuous_id.sub continuous_const),fun z => h.nonneg _,fun z hz => h.outside _ (by
    have := norm_sub_norm_le z q
    linarith only [hz,hq,this])⟩

theorem base_moved (h : Base f ρ) (q : Space) (hq : ‖q‖+ρ ≤ R) : Base (fun z => f (z-q)) R :=
  ⟨window_moved h.window q hq,by rw [integral_sub_right_eq_self f q]; exact h.mass⟩

/-- The moving windows on one cell of the terminal window are below one fixed window. -/
theorem twice_cells (N : Medium) (σ : N.I → ℝ≥0∞) {T : Finset Space} {χ : Space → Space → ℝ} (hχ : ∀ p ∈ T, ∀ x, 0 ≤ χ p x)
    (hh : ∀ x, 0 ≤ h x) (hs : ∀ x, h x*∑ p ∈ T, χ p x = h x) (hΦ : ∀ p ∈ T, ∀ b y, h b*χ p b ≠ 0 → Ψ (y-b) ≤ Φ (y-p)) :
    twice N σ Ψ h ≤ ∑ p ∈ T, N.read σ [fun x => Φ (x-p),fun x => Φ (x-p)] fun x => h x*χ p x := by
  have hV := N.volume_pos
  have hT := N.time_pos
  have hraw (b : N.I) : N.raw h b = ∑ p ∈ T, N.raw (fun x => h x*χ p x) b := by
    simp only [Medium.raw]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p hp => mul_nonneg (hh _) (hχ p hp _),← Finset.mul_sum,hs]
  have hread (p : Space) : N.read σ [fun x => Φ (x-p),fun x => Φ (x-p)] (fun x => h x*χ p x) =
      ∑ b, N.raw (fun x => h x*χ p x) b*load N.graph σ [N.mark fun x => Φ (x-p),N.mark fun x => Φ (x-p)] (Pi.single b 1) N.q := by
    have h₁ := final_end N.graph (σ := σ) (q := N.q) (l := [N.mark fun x => Φ (x-p),N.mark fun x => Φ (x-p)]) (X := fun _ => 1) measurable_const
      (N.raw fun x => h x*χ p x)
    simp only [final_one N.graph N.nonneg] at h₁
    exact h₁
  simp only [twice,hraw,hread,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun b _ => ?_
  by_cases hb : h (N.place b)*χ p (N.place b) = 0
  · have : N.raw (fun x => h x*χ p x) b = 0 := by
      change ENNReal.ofReal (h (N.place b)*χ p (N.place b)) = 0
      rw [hb,ENNReal.ofReal_zero]
    rw [this,zero_mul,zero_mul]
  · have hm : N.tag Ψ b ≤ N.mark fun x => Φ (x-p) := fun y =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hΦ p hp _ _ hb) (by positivity))
    exact mul_le_mul_right (mass_under _ N.nonneg (.cons hm (.cons hm .nil))) _

/-- The potential of one cell of the terminal window near the cell. -/
theorem pot_cell (hG : Regular G) {g : Space → ℝ} (hg : Window g ρ) (hn : ∀ b, g b ≠ 0 → ‖q-b‖ < d) {y : Space} {K : ℝ}
    (hK : ∀ e, ‖e‖ < d → G (y+e) ≤ K) : pot G g (y+q) ≤ K*∫ b, g b := by
  rw [← integral_const_mul]
  refine integral_mono (pot_integrable hG hg _) ((Order.Window.integrable hg).const_mul K) fun b => ?_
  by_cases hb : g b = 0
  · simp only [hb,mul_zero,le_refl]
  · refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg b)
    have := hK _ (hn b hb)
    rwa [← add_sub_assoc] at this

/-- The bound of one cell. -/
theorem cell_double (W : World ν η 𝒰 v) (hG : Regular (clean (green ν v))) (ht : 0 < t) (hB : Base B ρ) (hBt : Leg t (flatten B))
    (hBq : Leg t (flatten fun z => B (z-q))) (hΦ : ∀ x, 0 ≤ Φ x) (hκ : Window κ R) (hf : Window f R) {a K₁ m : ℝ} (ha : 0 < a) (hK₁ : 0 ≤ K₁) (hm : 0 ≤ m) (hω : 0 ≤ ω)
    (h₁ : ∀ x, Φ x ≠ 0 → a ≤ pot (clean (green ν v)) B x) (h₂ : ∀ x, Φ x ≠ 0 → pot (clean (green ν v)) κ (x+q) ≤ K₁)
    (h₃ : ∀ x, Φ x ≠ 0 → pot (clean (green ν v)) f (x+q) ≤ (clean (green ν v) x+ω)*m)
    (h₄ : ∀ x, Φ x ≠ 0 → ‖x.ofLp‖ < t ∧ ‖(x+q).ofLp‖ < t) :
    double (flatten (trade (clean (green ν v)) (fun z => B (z-q)) κ fun x => Φ (x-q)))
      (flatten (trade (clean (green ν v)) (fun z => B (z-q)) f fun x => Φ (x-q)))
        ((limitField ν 𝒰 v t).n (flatten fun z => B (z-q)) (flatten fun z => B (z-q))) ≤
      ENNReal.ofReal (K₁/a*(m/a))*double (flatten Φ) (fun y => flatten Φ y*(core ν v y+ω)) ((limitField ν 𝒰 v t).n (flatten B) (flatten B)) := by
  let G := clean (green ν v)
  let q' := q.ofLp
  have e : flatten (fun z => B (z-q)) = move q' (flatten B) := rfl
  have hmv := double_moved (φ := flatten Φ) (ψ := fun y => flatten Φ y*(core ν v y+ω)) W ht q' hBt (by rw [← e]; exact hBq)
    (fun X hX => h₄ (WithLp.toLp 2 X) hX) fun X hX => h₄ (WithLp.toLp 2 X) (left_ne_zero_of_mul hX)
  rw [e,← hmv]
  have hbq (x : Space) : pot G (fun z => B (z-q)) x = pot G B (x-q) := pot_moved G B q x
  have hc₀ (y : Point 2) : 0 ≤ core ν v y := hG.nonneg _
  refine double_scaled (fun X => hΦ _) (fun X => ?_) (fun X => ?_) (by positivity) (by positivity) (fun X => ?_) fun X => ?_
  · exact mul_nonneg (hΦ _) (div_nonneg (hG.pot_nonneg hκ.nonneg _) (hG.pot_nonneg (fun z => hB.window.nonneg _) _))
  · exact mul_nonneg (hΦ _) (div_nonneg (hG.pot_nonneg hf.nonneg _) (hG.pot_nonneg (fun z => hB.window.nonneg _) _))
  · let x : Space := WithLp.toLp 2 X
    change Φ (x-q)*(pot G κ x/pot G (fun z => B (z-q)) x) ≤ K₁/a*Φ (x-q)
    by_cases h : Φ (x-q) = 0
    · rw [h,zero_mul,mul_zero]
    rw [mul_comm,hbq]
    refine mul_le_mul_of_nonneg_right ?_ (hΦ _)
    have := h₂ _ h
    rw [sub_add_cancel] at this
    exact div_le_div₀ hK₁ this ha (h₁ _ h)
  · let x : Space := WithLp.toLp 2 X
    change Φ (x-q)*(pot G f x/pot G (fun z => B (z-q)) x) ≤ m/a*(Φ (x-q)*(G (x-q)+ω))
    by_cases h : Φ (x-q) = 0
    · rw [h,zero_mul,zero_mul,mul_zero]
    rw [hbq]
    have h₅ := h₃ _ h
    rw [sub_add_cancel] at h₅
    have h₆ : 0 ≤ (G (x-q)+ω)*m := mul_nonneg (add_nonneg (hG.nonneg _) hω) hm
    have h₇ := div_le_div₀ h₆ h₅ ha (h₁ _ h)
    refine (mul_le_mul_of_nonneg_left h₇ (hΦ _)).trans_eq ?_
    ring

/-- A function with a limit at zero which exceeds its value by little at some small argument. -/
theorem small_parameter {I m A V ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧
    (I+2*s*m)/(A*(1-s))^2*(V+2*s) ≤ I/A^2*V+ε := by
  have hc : ContinuousAt (fun s : ℝ => (I+2*s*m)/(A*(1-s))^2*(V+2*s)) 0 := by
    have hn : (A*(1-(0:ℝ)))^2 ≠ 0 := by rw [sub_zero,mul_one]; positivity
    exact ((by fun_prop : ContinuousAt (fun s : ℝ => I+2*s*m) 0).div (by fun_prop) hn).mul (by fun_prop)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min (r/2) (1/2),by positivity,min_le_right _ _,?_⟩
  have h₁ := h (x := min (r/2) (1/2)) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith only [hr]))
  rw [Real.dist_eq] at h₁
  have h₂ := (abs_lt.mp h₁).2
  simp only [mul_zero,zero_mul,add_zero,sub_zero,mul_one] at h₂
  linarith only [h₂]

/-- The limit bound of the second moment for a focused window at a small scale. -/
theorem twice_upper (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 < α)
    (hT : Forked ν 𝒰 v α) {r : Demand} (hr : r.Ample) (hE : Easy hj.free v 𝒰 r) (hwd : ∀ i, (S i).Wide (Faithful ν) (v i))
    (hq : ∀ i, 0 ≤ (S i).q) (hQ : ∀ i, (S i).q ≤ 1) (hsp : Sparse 𝒰 (media hj.free v S hq) ρ₁ ρ)
    (FM : Flat 𝒰 (media hj.free v S hq) (clean (green ν v)) α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S hq) ρ fun i => (media hj.free v S hq i).spot κ)
    (hκ : Window κ ρ) (hh : Window h ρ₀) (hρn : 0 ≤ ρ₀) (hρ₀ : ρ₀ < ρ₁) (hρ₁ : ρ₁ < ρ) (ht : 0 < t) (htρ : ρ₁ < t) {b : Point 2 → ℝ} (hb : Continuous b) (hb₀ : 0 ≤ b)
    (hbs : ∀ q, b q ≠ 0 → q ∈ belt t (64*t)) (hbn : b ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ Ψ, Window Ψ δ₁ →
      (∃ r : ℝ, 0 < r ∧ ∀ x, Ψ x ≠ 0 → r ≤ ‖x‖) →
        2*double (flatten Ψ) (fun y => flatten Ψ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤ ENNReal.ofReal (α^2*magnet ν 𝒰 v b 0^2+ε₀) →
          Below 𝒰 (fun i => 2*twice (media hj.free v S hq i) ((media hj.free v S hq i).spot κ) Ψ h)
            fun _ => ENNReal.ofReal (α^2*(∫ x, h x*pot (clean (green ν v)) κ x)+ε) := by
  classical
  have hη := W.pos
  have hη' := W.small
  have hν := hj.free
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  let N := media hν v S hq
  -- the distant leg
  have hbt : Leg t b := ⟨hb,hb₀,HasCompactSupport.intro Local.belt_compact fun q hq => by by_contra h; exact hq (hbs q h),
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
  have hX₀ : ∀ y, 0 ≤ X y := Local.plateau_nonneg
  have hXs (x : Space) (hx : X x.ofLp ≠ 0) : r₀/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 8*δ₁ := by
    obtain ⟨h₁,h₂⟩ := Local.plateau_support (by positivity) (by positivity) hx
    have h₃ := flat_le x
    have h₄ := le_flat x
    exact ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
  have hX1 (x : Space) (h₁ : r₀/2 ≤ ‖x‖) (h₂ : ‖x‖ ≤ 2*δ₁) : X x.ofLp = 1 := by
    have h₃ := flat_le x
    have h₄ := le_flat x
    exact Local.plateau_one (by positivity) (by positivity) (by linarith only [h₁,h₄]) (h₃.trans h₂)
  obtain ⟨S₁,hS₁,s₁⟩ := Order.Window.bounded hΨ
  obtain ⟨S₂,hS₂,s₂⟩ := hG.away (r₀/8) (8*δ₁) (by positivity)
  let Z := S₁+S₂
  have hZ : 0 < Z := by positivity
  let H := (limitField ν 𝒰 v t).n b b
  have hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2 := field_n_measurable W hbt hbt
  have hXspread : Local.Spread (4*δ₁) X := ⟨Local.plateau_continuous,hX₀,fun y hy => by
    have := (Local.plateau_support (by positivity) (by positivity) hy).2
    linarith only [this]⟩
  have hXfin : double X X H ≠ ⊤ := Local.cross_finite W hXspread hXspread hbt (by linarith only [d₄,hρ₀,hδ₁,hρn])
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
  have hΦw : Window Φ (8*δ₁) := ⟨hΨ.continuous.add (continuous_const.mul (Local.plateau_continuous.comp (PiLp.continuous_ofLp 2 _))),hΦ₀,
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
    have hup := pair_upper hj hη hη' h𝒰 W hα.le hT hr hE hwd hq hQ hsp FM SM hκ (Order.Window.mono (hg p hp) (hρ₀.le.trans hρ₁.le)) wΦ wΦ hρ₁ htρ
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
