module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Reflect

/-! On symmetric leg windows the pairs of legs at the origin are a fixed multiple of the product of the legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open Harmonic.Magnetic (length length_pos)
open Harmonic.Pair (axisPoint)
open scoped ENNReal Topology

variable {F : Field} {t L ε : ℝ} {a b f g : Point 2 → ℝ} {x y : Point 2}

/-- A nonzero symmetric leg window in a thin shell far from the origin. -/
structure Even (t L : ℝ) (a : Point 2 → ℝ) : Prop where
  continuous : Continuous a
  nonneg : 0 ≤ a
  inside : ∀ q, a q ≠ 0 → 64*t ≤ ‖q‖ ∧ ‖q‖ ≤ L
  fold : ∀ q, a (fold q) = a q
  nonzero : a ≠ 0

theorem Even.leg (ha : Even t L a) : Leg (64*t) a :=
  ⟨ha.continuous,ha.nonneg,HasCompactSupport.intro (isCompact_closedBall (0:Point 2) L) fun q hq => by
    by_contra h
    exact hq (mem_closedBall_zero_iff.mpr (ha.inside q h).2),fun q hq => (ha.inside q hq).1⟩

theorem turned_leg {r s : ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1) {h : Point 2} (hf : Leg s f)
    (hs : 3*(r+‖h‖) ≤ s) : Leg r (turned Q h f) := by
  have hQ' : Q.transpose.transpose*Q.transpose = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hQ
  let e := (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q.transpose hQ').toHomeomorph
  have hc := hf.compact.comp_homeomorph ((Homeomorph.subRight h).trans e)
  refine ⟨hf.continuous.comp (((Homeomorph.subRight h).trans e).continuous),fun q => hf.nonneg (Q.transpose.mulVec (q-h)),hc,fun q hq => ?_⟩
  have h₁ := hf.clear _ hq
  have h₂ := turn_norm hQ' (q-h)
  linarith only [h₁,h₂,hs,norm_sub_le q h]

/-- The pairs of legs form a positive matrix on symmetric windows. -/
theorem Frame.positive (S : Frame F (belt t L) t) (M : Mirrored F t) (hL : 64*t ≤ L) (ha : Even t L a)
    (hb : Even t L b) (ja : 0 < F.J a a 0) (jb : 0 < F.J b b 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*(u*v)*F.J a b 0 ≤ u^2*F.J a a 0+v^2*F.J b b 0 := by
  have h := S.law
  have ht := h.pos
  let P := plateau (32*t) (2*L)
  let R := plateau (8*t) (8*L)
  have hL₀ : 0 < L := by linarith only [ht,hL]
  have R₁ (q) (hq : R q ≠ 0) : 4*t ≤ ‖q‖ ∧ ‖q‖ ≤ 16*L := by
    obtain ⟨k₁,k₂⟩ := plateau_support (by positivity) (by positivity) hq
    exact ⟨by linarith only [k₁],by linarith only [k₂]⟩
  have P₁ (q) (hq : P q ≠ 0) : 16*t ≤ ‖q‖ ∧ ‖q‖ ≤ 4*L := by
    obtain ⟨k₁,k₂⟩ := plateau_support (by positivity) (by positivity) hq
    exact ⟨by linarith only [k₁],by linarith only [k₂]⟩
  have hsup {φ : Point 2 → ℝ} {l : ℝ} (hh : ∀ q, φ q ≠ 0 → ‖q‖ ≤ l) : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall (0:Point 2) l) fun q hq => by
      by_contra hn
      exact hq (mem_closedBall_zero_iff.mpr (hh q hn))
  have hR : Leg (4*t) R := ⟨plateau_continuous,plateau_nonneg,hsup fun q hq => (R₁ q hq).2,fun q hq => (R₁ q hq).1⟩
  have hP : Leg (16*t) P := ⟨plateau_continuous,plateau_nonneg,hsup fun q hq => (P₁ q hq).2,fun q hq => (P₁ q hq).1⟩
  have hR₀ : R ≠ 0 := fun h₀ => by
    have := plateau_one (y := (fun _ => 8*t : Point 2)) (η := 8*t) (r := 8*L) (by positivity) (by positivity)
      (by rw [pi_norm_const,Real.norm_of_nonneg (by positivity)])
      (by rw [pi_norm_const,Real.norm_of_nonneg (by positivity)]; linarith only [hL,ht])
    change R _ = 1 at this
    rw [h₀] at this
    exact zero_ne_one this
  have la := (ha.leg).weaken (show t ≤ 64*t by linarith only [ht])
  have lb := (hb.leg).weaken (show t ≤ 64*t by linarith only [ht])
  have lP := hP.weaken (show t ≤ 16*t by linarith only [ht])
  have lR := hR.weaken (show t ≤ 4*t by linarith only [ht])
  obtain ⟨A,hA⟩ := ha.continuous.bounded_above_of_compact_support la.compact
  obtain ⟨B,hB⟩ := hb.continuous.bounded_above_of_compact_support lb.compact
  let C := max (max A B) 0
  have hC : 0 ≤ C := le_max_right ..
  have hle {f : Point 2 → ℝ} (hf : Even t L f) (hh : ∀ q, ‖f q‖ ≤ C) : f ≤ C • P := fun q => by
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hq : f q = 0
    · rw [hq]; exact mul_nonneg hC (plateau_nonneg q)
    · obtain ⟨k₁,k₂⟩ := hf.inside q hq
      rw [show P q = 1 from plateau_one (by positivity) (by positivity) (by linarith only [k₁,ht])
        (by linarith only [k₂,hL₀]),mul_one]
      exact (le_abs_self _).trans (hh q)
  have ca := hle ha fun q => (hA q).trans ((le_max_left ..).trans (le_max_left ..))
  have cb := hle hb fun q => (hB q).trans ((le_max_right ..).trans (le_max_left ..))
  have caR : a ≤ C • R := ca.trans fun q => by
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC
    by_cases hq : P q = 0
    · rw [hq]; exact plateau_nonneg q
    · obtain ⟨k₁,k₂⟩ := P₁ q hq
      rw [show R q = 1 from plateau_one (by positivity) (by positivity) (by linarith only [k₁,ht]) (by linarith only [k₂,hL₀])]
      exact plateau_le q
  have jR : 0 < F.J R R 0 := pos_of_mul_pos_right (ja.trans_le (h.J_le la lR hC caR 0)) (sq_nonneg C)
  -- the estimate with a small error
  have key (ε : ℝ) (hε : 0 < ε) : 2*(u*v)*(F.J a b 0-ε) ≤ u^2*(F.J a a 0+ε)+v^2*(F.J b b 0+ε) +
      (u+v)^2*(ε*(2*C+ε))*(F.J R R 0+ε) := by
    obtain ⟨d₁,hd₁,ua⟩ := Metric.uniformContinuous_iff.mp (la.compact.uniformContinuous_of_continuous ha.continuous) ε hε
    obtain ⟨d₂,hd₂,ub⟩ := Metric.uniformContinuous_iff.mp (lb.compact.uniformContinuous_of_continuous hb.continuous) ε hε
    let d := min d₁ d₂
    have hd : 0 < d := lt_min hd₁ hd₂
    let e := min (1/4) (d/(8*L))
    have he : 0 < e := by positivity
    have e₁ : e ≤ 1/4 := min_le_left ..
    have e₂ : e*(4*L) ≤ d/2 := by
      have : e ≤ d/(8*L) := min_le_right ..
      rw [le_div_iff₀ (by positivity)] at this
      linarith only [this]
    obtain ⟨κ,hκ,hκ',htilt⟩ := slim_tilt he
    let δ := min (t/8) (d/8)
    have hδ : 0 < δ := by positivity
    obtain ⟨φ,hφ⟩ := S.probe hκ hκ' ha.continuous ha.nonneg (fun q hq => ⟨by linarith only [(ha.inside q hq).1,ht],
      by linarith only [(ha.inside q hq).2,hL₀]⟩) ha.nonzero hb.continuous hb.nonneg (fun q hq =>
        ⟨by linarith only [(hb.inside q hq).1,ht],by linarith only [(hb.inside q hq).2,hL₀]⟩) hb.nonzero
          hR.continuous hR.nonneg (fun q hq => R₁ q hq) hR₀ ja jb jR hδ hε
    have point (y : Point 2) (hy : φ y ≠ 0) : u*v*(F.n a b 0 y+F.n b a 0 y) ≤ u^2*F.n a a 0 y+v^2*F.n b b 0 y +
        (u+v)^2*(ε*(2*C+ε))*F.n R R 0 y := by
      have hyn : y ≠ 0 := fun h₀ => by
        obtain ⟨η,hη,haw⟩ := hφ.mark.away
        have := haw y hy
        rw [h₀,sub_zero,norm_zero] at this
        exact absurd hη (not_lt.mpr this)
      have hyδ := hφ.small y hy
      have δ₁ : δ ≤ t/8 := min_le_left ..
      have δ₂ : δ ≤ d/8 := min_le_right ..
      obtain ⟨Q,σ,hσ,hQ,haxis,hclose⟩ := htilt y (hφ.slim y hy) hyn
      let s := length y/2
      have hs : 0 < s := half_pos (length_pos hyn)
      have hs' : s ≤ 3/2*δ := by
        have := (norm_length y).2
        change length y/2 ≤ _
        linarith only [this,hyδ]
      let h' := axisPoint (-(σ*s))
      have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have hh : ‖h'‖ = s := by rw [axis_norm,abs_neg,abs_mul,hσ',one_mul,abs_of_pos hs]
      have hQy : ‖Q.mulVec y‖ = 2*s := by
        rw [haxis,axis_norm,abs_mul,hσ',one_mul,abs_of_pos (length_pos hyn)]
        change _ = 2*(length y/2); ring
      have hend : Q.mulVec y+h' = axisPoint (σ*s) := by
        rw [haxis]
        ext i
        fin_cases i
        · simp [h',axisPoint,s]; ring
        · simp [h',axisPoint]
        · simp [h',axisPoint]
      have hQn (w : Point 2) : 3/4*‖w‖ ≤ ‖Q.transpose.mulVec w‖ ∧ ‖Q.transpose.mulVec w‖ ≤ 5/4*‖w‖ := by
        have k₁ := hclose w
        have k₂ := mul_le_mul_of_nonneg_right e₁ (norm_nonneg w)
        have k₃ := norm_sub_norm_le w (Q.transpose.mulVec w)
        have k₄ := norm_sub_norm_le (Q.transpose.mulVec w) w
        rw [norm_sub_rev] at k₃
        exact ⟨by linarith only [k₁,k₂,k₃],by linarith only [k₁,k₂,k₄]⟩
      have near {f : Point 2 → ℝ} (hf : Even t L f) (huf : ∀ ⦃p q : Point 2⦄, dist p q < d → |f p-f q| < ε) :
          turned Q h' f ≤ f+ε • P ∧ f ≤ turned Q h' f+ε • P := by
        have hq (q : Point 2) (hor : turned Q h' f q ≠ 0 ∨ f q ≠ 0) : P q = 1 ∧ |turned Q h' f q-f q| < ε := by
          have k₀ := hQn (q-h')
          have k₁ := norm_sub_norm_le q h'
          have k₂ := norm_sub_le q h'
          rw [hh] at k₁ k₂
          have k₃ : 32*t ≤ ‖q‖ ∧ ‖q‖ ≤ 2*L := by
            rcases hor with hor | hor
            · obtain ⟨g₁,g₂⟩ := hf.inside _ hor
              exact ⟨by linarith only [g₁,k₀.2,k₂,hs',δ₁,ht],by linarith only [g₂,k₀.1,k₁,hs',δ₁,ht,hL]⟩
            · obtain ⟨g₁,g₂⟩ := hf.inside _ hor
              exact ⟨by linarith only [g₁,ht],by linarith only [g₂,hL₀]⟩
          refine ⟨plateau_one (by positivity) (by positivity) k₃.1 k₃.2,huf ?_⟩
          rw [dist_eq_norm]
          have k₄ := norm_sub_le_norm_sub_add_norm_sub (Q.transpose.mulVec (q-h')) (q-h') q
          have k₅ : ‖q-h'-q‖ = s := by rw [sub_sub_cancel_left,norm_neg,hh]
          have k₆ := hclose (q-h')
          have k₇ := mul_le_mul_of_nonneg_left (show ‖q-h'‖ ≤ 4*L by linarith only [k₂,k₃.2,hs',δ₁,ht,hL]) he.le
          linarith only [k₄,k₅,k₆,k₇,e₂,hs',δ₂,hd]
        constructor <;> intro q <;> rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        · by_cases h₀ : turned Q h' f q = 0
          · rw [h₀]; exact add_nonneg (hf.nonneg q) (mul_nonneg hε.le (plateau_nonneg q))
          · obtain ⟨g₁,g₂⟩ := hq q (.inl h₀)
            rw [g₁]; linarith only [(abs_lt.mp g₂).2]
        · by_cases h₀ : f q = 0
          · rw [h₀]; exact add_nonneg (hf.nonneg _) (mul_nonneg hε.le (plateau_nonneg q))
          · obtain ⟨g₁,g₂⟩ := hq q (.inr h₀)
            rw [g₁]; linarith only [(abs_lt.mp g₂).1]
      have hPR : P ≤ turned Q h' R := fun q => by
        by_cases h₀ : P q = 0
        · rw [h₀]; exact plateau_nonneg _
        obtain ⟨g₁,g₂⟩ := P₁ q h₀
        have k₀ := hQn (q-h')
        have k₁ := norm_sub_norm_le q h'
        have k₂ := norm_sub_le q h'
        rw [hh] at k₁ k₂
        rw [turned,show R _ = 1 from plateau_one (by positivity) (by positivity)
          (by linarith only [g₁,k₀.1,k₁,hs',δ₁,ht]) (by linarith only [g₂,k₀.2,k₂,hs',δ₁,ht,hL])]
        exact plateau_le q
      have hturn {f : Point 2 → ℝ} {l : ℝ} (hf : Leg l f) (hl : 4*t ≤ l) (hzero : 3*(t+0) ≤ l) :
          Leg t (turned Q 0 f) ∧ Leg t (turned Q h' f) :=
        ⟨turned_leg hQ hf (by rw [norm_zero]; exact hzero),turned_leg hQ hf (by
          rw [hh]; linarith only [hl,hs',δ₁,ht])⟩
      have ta := hturn (ha.leg) (by linarith only [ht]) (by linarith only [ht])
      have tb := hturn (hb.leg) (by linarith only [ht]) (by linarith only [ht])
      have tR := hturn hR le_rfl (by linarith only [ht])
      have hyt : ‖y‖ < t := by linarith only [hyδ,δ₁,ht]
      have hQyt : ‖Q.mulVec y‖ < t := by rw [hQy]; linarith only [hs',δ₁,ht]
      have hht : ‖h'‖ < t := by rw [hh]; linarith only [hs',δ₁,ht]
      have hendt : ‖Q.mulVec y+h'‖ < t := by
        rw [hend,axis_norm,abs_mul,hσ',one_mul,abs_of_pos hs]; linarith only [hs',δ₁,ht]
      have turn {f g : Point 2 → ℝ} (hf : Leg t f) (hg : Leg t g) (tf : Leg t (turned Q 0 f) ∧ Leg t (turned Q h' f))
          (tg : Leg t (turned Q 0 g) ∧ Leg t (turned Q h' g)) : F.n f g 0 y =
            F.n (turned Q h' f) (turned Q h' g) h' (axisPoint (σ*s)) := by
        rw [h.turned_n M hQ hf hg tf.1 tg.1 tf.2 tg.2 hyt hQyt hht hendt,hend]
      obtain ⟨na,na'⟩ := near ha fun p q hpq => by
        have := ua (hpq.trans_le (min_le_left ..)); rwa [Real.dist_eq] at this
      obtain ⟨nb,nb'⟩ := near hb fun p q hpq => by
        have := ub (hpq.trans_le (min_le_right ..)); rwa [Real.dist_eq] at this
      let z := axisPoint (σ*s)
      have hPP : F.n P P h' z ≤ F.n R R 0 y := by
        rw [turn lR lR tR tR]
        exact (h.n_le lP tR.2 zero_le_one (by rwa [one_smul]) _ _).trans_eq (by rw [one_pow,one_mul])
      have up {f g : Point 2 → ℝ} (lf : Leg t f) (lg : Leg t g) (tf : Leg t (turned Q 0 f) ∧ Leg t (turned Q h' f))
          (tg : Leg t (turned Q 0 g) ∧ Leg t (turned Q h' g)) (nf : turned Q h' f ≤ f+ε • P)
          (ng : turned Q h' g ≤ g+ε • P) (cf : f ≤ C • P) (cg : g ≤ C • P) :
          F.n f g 0 y ≤ F.n f g h' z+ε*(2*C+ε)*F.n R R 0 y := by
        rw [turn lf lg tf tg]
        refine (h.close_n tf.2 tg.2 lf lg lP hε.le hC nf ng cf cg).trans ?_
        exact add_le_add_right (mul_le_mul_of_nonneg_left hPP (by positivity)) _
      have reflect := M.reflect a b s la lb ha.fold hb.fold hs (by linarith only [hs',δ₁,ht]) u (-v)
      have hreal : u*v*(F.n a b h' z+F.n b a h' z) ≤ u^2*F.n a a h' z+v^2*F.n b b h' z := by
        rcases hσ with rfl | rfl
        · have e₁ : h' = axisPoint (-s) := by simp only [h',one_mul]
          have e₂ : z = axisPoint s := by simp only [z,one_mul]
          rw [e₁,e₂]; linarith only [reflect]
        · have e₁ : h' = axisPoint s := by simp only [h',neg_one_mul,neg_neg]
          have e₂ : z = axisPoint (-s) := by simp only [z,neg_one_mul]
          rw [e₁,e₂,h.symm_n a b (axisPoint s),h.symm_n b a (axisPoint s),h.symm_n a a (axisPoint s),
            h.symm_n b b (axisPoint s)]
          linarith only [reflect]
      have lo {f : Point 2 → ℝ} (hf : Even t L f) (lf : Leg t f) (tf : Leg t (turned Q 0 f) ∧ Leg t (turned Q h' f))
          (nf : f ≤ turned Q h' f+ε • P) (nf' : turned Q h' f ≤ f+ε • P) (cf : f ≤ C • P) :
          F.n f f h' z ≤ F.n f f 0 y+ε*(2*C+ε)*F.n R R 0 y := by
        rw [turn lf lf tf tf]
        have q₁ := (h.linear_n f h' z lf).close lf tf.2 lP hε.le nf
        have q₂ := (h.n_right (x := h') (y := z) tf.2).close lf tf.2 lP hε.le nf
        have q₃ := (h.n_right (x := h') (y := z) lP).scale_le lf lP hC cf
        have q₄ := (h.linear_n P h' z lP).close tf.2 lf lP hε.le nf'
        have q₅ := (h.linear_n P h' z lP).scale_le lf lP hC cf
        have q₆ := mul_le_mul_of_nonneg_left q₃ hε.le
        have q₇ := mul_le_mul_of_nonneg_left (q₄.trans (add_le_add_left q₅ _)) hε.le
        have q₈ := mul_le_mul_of_nonneg_left hPP (show 0 ≤ ε*(2*C+ε) by positivity)
        linarith only [q₁,q₂,q₆,q₇,q₈]
      have u₁ := up la lb ta tb na nb ca cb
      have u₂ := up lb la tb ta nb na cb ca
      have l₁ := lo ha la ta na' na ca
      have l₂ := lo hb lb tb nb' nb cb
      have w₁ := mul_le_mul_of_nonneg_left (add_le_add u₁ u₂) (mul_nonneg hu hv)
      have w₂ := mul_le_mul_of_nonneg_left l₁ (sq_nonneg u)
      have w₃ := mul_le_mul_of_nonneg_left l₂ (sq_nonneg v)
      linarith only [w₁,w₂,w₃,hreal]
    have fin {f g : Point 2 → ℝ} (hf : Leg t f) (hg : Leg t g) : mass φ (F.n f g 0) ≠ ⊤ :=
      (h.form f g 0 φ hf hg (by rw [norm_zero]; exact ht) hφ.mark).2.1
    have meas {f g : Point 2 → ℝ} (hf : Leg t f) (hg : Leg t g) :
        Measurable fun y => ENNReal.ofReal (φ y)*ENNReal.ofReal (F.n f g 0 y) :=
      measurable_part hφ.mark.continuous ((h.measurable_n f g hf hg).comp (measurable_const.prodMk measurable_id))
    have hE : 0 ≤ (u+v)^2*(ε*(2*C+ε)) := by positivity
    have integrated : ENNReal.ofReal (u*v)*(mass φ (F.n a b 0)+mass φ (F.n b a 0)) ≤
        ENNReal.ofReal (u^2)*mass φ (F.n a a 0)+ENNReal.ofReal (v^2)*mass φ (F.n b b 0) +
          ENNReal.ofReal ((u+v)^2*(ε*(2*C+ε)))*mass φ (F.n R R 0) := by
      have m₂ : Measurable fun y => ENNReal.ofReal (u^2)*(ENNReal.ofReal (φ y)*ENNReal.ofReal (F.n a a 0 y)) +
          ENNReal.ofReal (v^2)*(ENNReal.ofReal (φ y)*ENNReal.ofReal (F.n b b 0 y)) :=
        ((meas la la).const_mul _).add ((meas lb lb).const_mul _)
      simp only [mass]
      rw [← lintegral_add_left (meas la lb),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left ((meas la la).const_mul _),
        ← lintegral_add_left m₂]
      refine lintegral_mono fun y => ?_
      by_cases hy : φ y = 0
      · simp [hy]
      have g₁ := (h.linear_n b 0 y lb).nonneg a la
      have g₂ := (h.linear_n a 0 y la).nonneg b lb
      have g₃ := h.n_nonneg la 0 y
      have g₄ := h.n_nonneg lb 0 y
      have g₅ := h.n_nonneg lR 0 y
      have := mul_le_mul_right (ENNReal.ofReal_le_ofReal (point y hy)) (ENNReal.ofReal (φ y))
      rw [ENNReal.ofReal_mul (mul_nonneg hu hv),ENNReal.ofReal_add g₁ g₂,ENNReal.ofReal_add (by positivity)
        (mul_nonneg hE g₅),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (sq_nonneg u),
        ENNReal.ofReal_mul (sq_nonneg v),ENNReal.ofReal_mul hE] at this
      calc _ = ENNReal.ofReal (φ y)*(ENNReal.ofReal (u*v)*(ENNReal.ofReal (F.n a b 0 y)+ENNReal.ofReal (F.n b a 0 y))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have fa := ENNReal.mul_ne_top (a := ENNReal.ofReal (u^2)) ENNReal.ofReal_ne_top (fin la la)
    have fb := ENNReal.mul_ne_top (a := ENNReal.ofReal (v^2)) ENNReal.ofReal_ne_top (fin lb lb)
    have fR := ENNReal.mul_ne_top (a := ENNReal.ofReal ((u+v)^2*(ε*(2*C+ε)))) ENNReal.ofReal_ne_top (fin lR lR)
    have real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fa,fb⟩,fR⟩) integrated
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fa,fb⟩) fR,ENNReal.toReal_add fa fb,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (fin la lb) (fin lb la),
      ENNReal.toReal_ofReal (mul_nonneg hu hv),ENNReal.toReal_ofReal (sq_nonneg u),
      ENNReal.toReal_ofReal (sq_nonneg v),ENNReal.toReal_ofReal hE] at real
    have z₁ := mul_le_mul_of_nonneg_left (abs_le.mp hφ.mixed).1 (mul_nonneg hu hv)
    have z₂ := mul_le_mul_of_nonneg_left (abs_le.mp hφ.other).1 (mul_nonneg hu hv)
    have z₃ := mul_le_mul_of_nonneg_left (abs_le.mp hφ.first).2 (sq_nonneg u)
    have z₄ := mul_le_mul_of_nonneg_left (abs_le.mp hφ.last).2 (sq_nonneg v)
    have z₅ := mul_le_mul_of_nonneg_left (abs_le.mp hφ.cover).2 hE
    linarith only [real,z₁,z₂,z₃,z₄,z₅]
  have hl : Tendsto (fun ε : ℝ => u^2*(F.J a a 0+ε)+v^2*(F.J b b 0+ε)+(u+v)^2*(ε*(2*C+ε))*(F.J R R 0+ε) -
      2*(u*v)*(F.J a b 0-ε)) (𝓝[>] 0) (𝓝 (u^2*(F.J a a 0+0)+v^2*(F.J b b 0+0)+(u+v)^2*(0*(2*C+0))*(F.J R R 0+0) -
        2*(u*v)*(F.J a b 0-0))) := ((by fun_prop : Continuous fun ε : ℝ => u^2*(F.J a a 0+ε)+v^2*(F.J b b 0+ε)+
          (u+v)^2*(ε*(2*C+ε))*(F.J R R 0+ε)-2*(u*v)*(F.J a b 0-ε)).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun ε hε => sub_nonneg.mpr (key ε hε))
  simp only [add_zero,sub_zero,zero_mul,mul_zero] at this
  linarith only [this]

/-- The pairs of legs are a multiple of the product of the legs. -/
theorem Frame.rank (S : Frame F (belt t L) t) (M : Mirrored F t) (hL : 64*t ≤ L) (ha : Even t L a)
    (hb : Even t L b) (ja : 0 < F.J a a 0) (jb : 0 < F.J b b 0) : F.J a a 0*F.A b 0^2 = F.J b b 0*F.A a 0^2 ∧
      F.J a b 0*F.A a 0^2 = F.J a a 0*(F.A a 0*F.A b 0) := by
  have h := S.law
  have ht := h.pos
  have la := (ha.leg).weaken (show t ≤ 64*t by linarith only [ht])
  have lb := (hb.leg).weaken (show t ≤ 64*t by linarith only [ht])
  have hJ := (h.linear_J b 0 lb).nonneg a la
  have hJa := (h.linear_J a 0 la).nonneg a la
  have hJb := (h.linear_J b 0 lb).nonneg b lb
  refine rank_one (fun u v => ?_) (h.plain a b 0 la lb (by rw [norm_zero]; exact ht))
  have := S.positive M hL ha hb ja jb (abs_nonneg u) (abs_nonneg v)
  rw [sq_abs,sq_abs] at this
  have k := mul_le_mul_of_nonneg_right (neg_abs_le (u*v)) hJ
  rw [abs_mul] at k
  linarith only [this,k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
