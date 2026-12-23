module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TimedTail
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Shell

/-! The mass of the outer marks is a continuous function of the middle mark near the origin. A translation fixes the middle mark, and one integrable reading with larger windows dominates all translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}
  {h X X₀ : Point 2} {s C : ℝ}

/-- A window between the radii a and c which is one away from both of them. -/
def rim (a d c e : ℝ) (q : Point 2) : ℝ := max 0 (min 1 (min ((‖q‖-a)/d) ((c-‖q‖)/e)))

theorem rim_continuous (a d c e : ℝ) : Continuous (rim a d c e) := by unfold rim; fun_prop

theorem rim_nonneg (a d c e : ℝ) : 0 ≤ rim a d c e := fun _ => le_max_left ..

theorem rim_one {a d c e : ℝ} {q : Point 2} (hd : 0 < d) (he : 0 < e) (h₁ : a+d ≤ ‖q‖) (h₂ : ‖q‖ ≤ c-e) : rim a d c e q = 1 := by
  have k₁ : 1 ≤ (‖q‖-a)/d := (le_div_iff₀ hd).mpr (by linarith only [h₁])
  have k₂ : 1 ≤ (c-‖q‖)/e := (le_div_iff₀ he).mpr (by linarith only [h₂])
  rw [rim,min_eq_left (le_min k₁ k₂),max_eq_right zero_le_one]

theorem rim_support {a d c e : ℝ} {q : Point 2} (hd : 0 < d) (he : 0 < e) (h : rim a d c e q ≠ 0) : a ≤ ‖q‖ ∧ ‖q‖ ≤ c := by
  constructor <;> by_contra hn <;> refine h (max_eq_left ((min_le_right ..).trans ?_))
  · exact (min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hn]) hd.le)
  · exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hn]) he.le)

theorem rim_spread {a d c e : ℝ} (hd : 0 < d) (he : 0 < e) : Spread c (rim a d c e) :=
  ⟨rim_continuous a d c e,rim_nonneg a d c e,fun _ h => (rim_support hd he h).2⟩

theorem rim_leg {a d c e : ℝ} (hd : 0 < d) (he : 0 < e) : Leg a (rim a d c e) :=
  ⟨rim_continuous a d c e,rim_nonneg a d c e,HasCompactSupport.intro (isCompact_closedBall (0:Point 2) c) fun q hq => by
    by_contra hn
    exact hq (mem_closedBall_zero_iff.mpr (rim_support hd he hn).2),fun _ h => (rim_support hd he h).1⟩

/-- The mass of the outer marks for one middle mark. -/
def tailAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (t : ℝ) (b ψ : Point 2 → ℝ) (X : Point 2) : ℝ≥0∞ :=
  double ψ ψ fun y z => (limitField ν U v t).s b b y X z

/-- A finite average is finite at some point of the window. -/
theorem finite_somewhere {f : Point 2 → ℝ≥0∞} (hπ : Peak y δ π) (h : ∫⁻ X, ENNReal.ofReal (π X)*f X ≠ ⊤) :
    ∃ X, ‖X-y‖ < δ ∧ f X ≠ ⊤ := by
  by_contra! hn
  refine h ?_
  have e (X : Point 2) : ENNReal.ofReal (π X)*f X = ENNReal.ofReal (π X)*⊤ := by
    by_cases hX : π X = 0
    · rw [hX,ENNReal.ofReal_zero,zero_mul,zero_mul]
    · rw [hn X (hπ.near X hX)]
  rw [lintegral_congr e,lintegral_mul_const _ hπ.continuous.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hπ.integrable (.of_forall hπ.nonneg),hπ.mass,ENNReal.ofReal_one,one_mul]

variable (W : World ν η U v)
include W

/-- A common translation of three marks and of the leg window. -/
theorem shift_s {b' : Point 2 → ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hb' : Leg s b') (hx : Leg s (move h b))
    (hc : move h b ≤ C • b') (hy : ‖y+h‖ < s) (hX : ‖X+h‖ < s) (hz : ‖z+h‖ < s) :
    (limitField ν U v t).s b b y X z ≤ C^2*(limitField ν U v s).s b' b' (y+h) (X+h) (z+h) := by
  by_cases hd : ‖y‖ < t ∧ ‖X‖ < t ∧ ‖z‖ < t ∧ y ≠ X ∧ y ≠ z ∧ X ≠ z
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd
    refine le_trans (le_of_eq ?_) ((lawful W hs).s_le hx hb' hC hc _ _ _)
    rw [field_s h₁ h₂ h₃ h₄ h₅ h₆,field_s hy hX hz (fun e => h₄ (add_right_cancel e)) (fun e => h₅ (add_right_cancel e))
      fun e => h₆ (add_right_cancel e),both_move W h b b h₄ h₅ h₆]
  · rw [field_s_off hd]
    exact mul_nonneg (sq_nonneg C) (s_nonneg W hb' hb' _ _ _)

/-- The outer marks have finite mass, which is continuous in the middle mark at the origin. -/
theorem tail_continuous (ht : 0 < t) (hb : Leg t b) (hψ : Mark t 0 ψ) :
    tailAt ν U v t b ψ 0 ≠ ⊤ ∧ Tendsto (tailAt ν U v t b ψ) (𝓝 0) (𝓝 (tailAt ν U v t b ψ 0)) := by
  obtain ⟨r₀,hr₀,hin⟩ := hψ.inside
  obtain ⟨η₀,hη₀,haway⟩ := hψ.away
  obtain ⟨M,L,hB⟩ := hb.bump
  obtain ⟨A,hA⟩ := hψ.continuous.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r₀)
    fun q hq => by_contra fun hn => hq (mem_closedBall_zero_iff.mpr (hin q hn)))
  let r := max r₀ 0
  have hr : r < t := max_lt hr₀ ht
  have hr' : 0 ≤ r := le_max_right ..
  let d := (t-r)/5
  have hd : 0 < d := by change 0 < (t-r)/5; linarith only [hr]
  have e₁ : t = r+5*d := by change t = r+5*((t-r)/5); ring
  let s := r+3*d
  have hs : 0 < s := by positivity
  let ρ := min (d/2) (η₀/8)
  have hρ : 0 < ρ := by positivity
  have ρ₁ : ρ ≤ d/2 := min_le_left ..
  have ρ₂ : ρ ≤ η₀/8 := min_le_right ..
  let b' := rim s d (L+d+1) 1
  let ψ' := rim (η₀/2) (η₀/4) (r+2*d) d
  have hη₄ : 0 < η₀/4 := by positivity
  have hb' : Leg s b' := rim_leg hd one_pos
  have hψ' : Spread (r+2*d) ψ' := rim_spread hη₄ hd
  have hM := hB.scale_nonneg
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  -- a middle mark at which the larger reading is finite
  obtain ⟨X₀,hX₀,hfin⟩ : ∃ X₀, ‖X₀‖ < ρ ∧ tailAt ν U v s b' ψ' X₀ ≠ ⊤ := by
    obtain ⟨π,hπ⟩ := exists_peak (0:Point 2) hρ
    have hπs : Spread (r+2*d) π := ⟨hπ.continuous,hπ.nonneg,fun X hX => by
      have := hπ.near X hX; rw [sub_zero] at this; linarith only [this,ρ₁,hr',hd]⟩
    have hf : Far (η₀/4) π ψ' := fun X Y hX hY => by
      have k₁ := hπ.near X hX
      have k₂ := (rim_support hη₄ hd hY).1
      rw [sub_zero] at k₁
      rw [dist_comm,dist_eq_norm]
      linarith only [norm_sub_norm_le Y X,k₁,k₂,ρ₂,hη₀]
    have hrs : r+2*d < s := by change _ < r+3*d; linarith only [hd]
    have h₁ := tail_finite W hπs hψ' hf hb' hrs hη₄
    rw [slab_swap W hπs hψ' hψ' hf hf hb' hrs hη₄] at h₁
    obtain ⟨X₀,h₂,h₃⟩ := finite_somewhere hπ h₁
    exact ⟨X₀,by rwa [sub_zero] at h₂,h₃⟩
  -- the readings after the translation which moves the middle mark to X₀
  have hm := field_s_measurable W hb hb
  have hm' := field_s_measurable W hb' hb'
  have hcs := continuous_field_s W hb hb
  let F : Point 2 → Point 2 × Point 2 → ℝ≥0∞ := fun X p => ENNReal.ofReal (ψ (p.1-(X₀-X)))*(ENNReal.ofReal (ψ (p.2-(X₀-X)))*
    ENNReal.ofReal ((limitField ν U v t).s b b (p.1-(X₀-X)) X (p.2-(X₀-X))))
  let G : Point 2 × Point 2 → ℝ≥0∞ := fun p => ENNReal.ofReal (A^2*M^2)*(ENNReal.ofReal (ψ' p.1)*(ENNReal.ofReal (ψ' p.2)*
    ENNReal.ofReal ((limitField ν U v s).s b' b' p.1 X₀ p.2)))
  have hF (X : Point 2) : tailAt ν U v t b ψ X = ∫⁻ p, F X p ∂volume.prod volume := by
    rw [tailAt,double_product hψ.continuous hψ.continuous (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))]
    exact (lintegral_sub_right_eq_self (μ := (volume : Measure (Point 2)).prod volume) (fun p : Point 2 × Point 2 => ENNReal.ofReal (ψ p.1)*(ENNReal.ofReal (ψ p.2)*
      ENNReal.ofReal ((limitField ν U v t).s b b p.1 X p.2))) (X₀-X,X₀-X)).symm
  have hFm (X : Point 2) : Measurable (F X) := by
    have c₁ : Measurable fun p : Point 2 × Point 2 => p.1-(X₀-X) := measurable_fst.sub_const _
    have c₂ : Measurable fun p : Point 2 × Point 2 => p.2-(X₀-X) := measurable_snd.sub_const _
    exact (hψ.continuous.measurable.comp c₁).ennreal_ofReal.mul ((hψ.continuous.measurable.comp c₂).ennreal_ofReal.mul
      (hm.comp (c₁.prodMk (measurable_const.prodMk c₂))).ennreal_ofReal)
  have hGfin : ∫⁻ p, G p ∂volume.prod volume ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rwa [tailAt,double_product hψ'.continuous hψ'.continuous
      (hm'.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))] at hfin
  have hbound (X : Point 2) (hX : ‖X‖ < ρ) (p : Point 2 × Point 2) : F X p ≤ G p := by
    let h := X₀-X
    have hh : ‖h‖ ≤ 2*ρ := by linarith only [norm_sub_le X₀ X,hX,hX₀]
    by_cases g₁ : ψ (p.1-h) = 0
    · simp only [F]; rw [g₁,ENNReal.ofReal_zero,zero_mul]; exact zero_le
    by_cases g₂ : ψ (p.2-h) = 0
    · simp only [F]; rw [g₂,ENNReal.ofReal_zero,zero_mul,mul_zero]; exact zero_le
    have near {q : Point 2} (g : ψ (q-h) ≠ 0) : ψ' q = 1 ∧ ‖q‖ < s := by
      have k₁ := (hin _ g).trans (le_max_left r₀ 0)
      have k₂ := haway _ g
      rw [sub_zero] at k₂
      have k₃ := norm_sub_le q h
      have k₄ := norm_sub_norm_le q h
      change ‖q-h‖ ≤ r at k₁
      refine ⟨rim_one hη₄ hd (by linarith only [k₂,k₃,hh,ρ₂]) (by linarith only [k₁,k₄,hh,ρ₁]),?_⟩
      change _ < r+3*d
      linarith only [k₁,k₄,hh,ρ₁,hd]
    obtain ⟨n₁,s₁⟩ := near g₁
    obtain ⟨n₂,s₂⟩ := near g₂
    have hmove : Leg s (move h b) := (hb.move h).weaken (by change r+3*d ≤ _; linarith only [hh,ρ₁,e₁,hd])
    have hle : move h b ≤ M • b' := fun q => by
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases hq : b (q-h) = 0
      · rw [move,hq]; exact mul_nonneg hM (rim_nonneg ..)
      · have k₁ := hb.clear _ hq
        have k₂ := hB.support _ hq
        have k₃ := norm_sub_le q h
        have k₄ := norm_sub_norm_le q h
        rw [show b' q = 1 from rim_one hd one_pos (by change r+3*d+d ≤ _; linarith only [k₁,k₃,hh,ρ₁,e₁])
          (by linarith only [k₂,k₄,hh,ρ₁]),mul_one]
        exact hB.upper _
    have hX₀s : ‖X+h‖ < s := by
      rw [show X+h = X₀ from add_sub_cancel ..]
      change _ < r+3*d
      linarith only [hX₀,ρ₁,hr',hd]
    have key := shift_s (t := t) W (h := h) (y := p.1-h) (z := p.2-h) (X := X) hM hs hb' hmove hle (by rwa [sub_add_cancel]) hX₀s (by rwa [sub_add_cancel])
    rw [sub_add_cancel,sub_add_cancel,show X+h = X₀ from add_sub_cancel ..] at key
    have q (y : Point 2) : ψ y ≤ A := (le_abs_self _).trans (hA y)
    change ENNReal.ofReal (ψ (p.1-h))*(ENNReal.ofReal (ψ (p.2-h))*ENNReal.ofReal ((limitField ν U v t).s b b (p.1-h) X (p.2-h))) ≤
      ENNReal.ofReal (A^2*M^2)*(ENNReal.ofReal (ψ' p.1)*(ENNReal.ofReal (ψ' p.2)*ENNReal.ofReal ((limitField ν U v s).s b' b' p.1 X₀ p.2)))
    rw [n₁,n₂,ENNReal.ofReal_one,one_mul,one_mul,← ENNReal.ofReal_mul (hψ.nonneg _),← ENNReal.ofReal_mul (hψ.nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs₀ := s_nonneg W hb hb (p.1-h) X (p.2-h)
    calc _ ≤ A*(A*(M^2*(limitField ν U v s).s b' b' p.1 X₀ p.2)) :=
          mul_le_mul (q _) (mul_le_mul (q _) key hs₀ hA₀) (mul_nonneg (hψ.nonneg _) hs₀) hA₀
      _ = _ := by ring
  have h₀ : ‖(0:Point 2)‖ < ρ := by rw [norm_zero]; exact hρ
  refine ⟨?_,?_⟩
  · rw [hF 0]
    exact ne_top_of_le_ne_top hGfin (lintegral_mono fun p => hbound 0 h₀ p)
  rw [hF 0]
  refine Tendsto.congr (fun X => (hF X).symm) ?_
  refine tendsto_lintegral_filter_of_dominated_convergence G (.of_forall hFm) ?_ hGfin ?_
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h₀] with X hX
    exact .of_forall (hbound X hX)
  filter_upwards [ae_off_diagonal] with p hp
  have c (q : Point 2) : Tendsto (fun X : Point 2 => q-(X₀-X)) (𝓝 0) (𝓝 (q-(X₀-0))) :=
    (by fun_prop : Continuous fun X : Point 2 => q-(X₀-X)).tendsto 0
  let K : Set (Point 2) := {q | ‖q‖ ≤ r₀ ∧ η₀ ≤ ‖q‖}
  have hK : IsClosed K := (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const continuous_norm)
  have off (q : Point 2) (hq : q ∉ K) : ψ q = 0 := by_contra fun hn => hq ⟨hin q hn,by simpa only [sub_zero] using haway q hn⟩
  have gone (q : Point 2) (hq : q-(X₀-0) ∉ K) : ∀ᶠ X : Point 2 in 𝓝 0, ψ (q-(X₀-X)) = 0 :=
    ((c q).eventually (hK.isOpen_compl.mem_nhds hq)).mono fun X hX => off _ hX
  by_cases k₁ : p.1-(X₀-0) ∈ K
  · by_cases k₂ : p.2-(X₀-0) ∈ K
    · have hψc (q : Point 2) := (ENNReal.continuous_ofReal.tendsto _).comp ((hψ.continuous.tendsto _).comp (c q))
      have hne {q : Point 2} (hq : q ∈ K) : q ≠ 0 := fun e => by
        have := hq.2; rw [e,norm_zero] at this; exact absurd hη₀ (not_lt.mpr this)
      have hP : ((p.1-(X₀-0),0,p.2-(X₀-0)) : Point 2 × Point 2 × Point 2) ∈ {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧
          ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} :=
        ⟨k₁.1.trans_lt hr₀,by change ‖(0:Point 2)‖ < t; rwa [norm_zero],k₂.1.trans_lt hr₀,hne k₁,fun e => hp (sub_left_injective e),(hne k₂).symm⟩
      have hsc := (hcs.continuousAt (three_open.mem_nhds hP)).tendsto.comp ((c p.1).prodMk_nhds (tendsto_id.prodMk_nhds (c p.2)))
      have hsc' := (ENNReal.continuous_ofReal.tendsto _).comp hsc
      exact ENNReal.Tendsto.mul (hψc p.1) (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
        (ENNReal.Tendsto.mul (hψc p.2) (.inr ENNReal.ofReal_ne_top) hsc' (.inr ENNReal.ofReal_ne_top)) (.inr ENNReal.ofReal_ne_top)
    · have z₀ : F 0 p = 0 := by simp only [F]; rw [off _ k₂,ENNReal.ofReal_zero,zero_mul,mul_zero]
      rw [z₀]
      exact tendsto_const_nhds.congr' ((gone p.2 k₂).mono fun X hX => by
        simp only [F]; rw [hX,ENNReal.ofReal_zero,zero_mul,mul_zero])
  · have z₀ : F 0 p = 0 := by simp only [F]; rw [off _ k₁,ENNReal.ofReal_zero,zero_mul]
    rw [z₀]
    exact tendsto_const_nhds.congr' ((gone p.1 k₁).mono fun X hX => by simp only [F]; rw [hX,ENNReal.ofReal_zero,zero_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
