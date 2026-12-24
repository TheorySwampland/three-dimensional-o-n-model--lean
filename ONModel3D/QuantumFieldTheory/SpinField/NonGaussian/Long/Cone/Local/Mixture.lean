module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Shell

/-! A mixture of many sparse shells. Its potential at the origin is one, and the mass of two marks on it approaches one half of the value of a constant time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg Mark Forked limitField double magnet Setting Shell Round Held move field_n_measurable lawful)
open Harmonic (Limit.Joint)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t C δ c₀ : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {a b B : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ}


/-- The potential of one shell at the origin. -/
def weightOf (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (ψ : ℕ → Point 2 → ℝ) (k : ℕ) : ℝ := (Local.mass (ψ k) (core ν v)).toReal

theorem weight_top (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hψ : ∀ k, Mark t 0 (ψ k)) (k : ℕ) :
    Local.mass (ψ k) (core ν v) = ENNReal.ofReal (weightOf ν v ψ k) := by
  refine (ENNReal.ofReal_toReal ?_).symm
  rw [mass_total (core ν v) (ψ k) (hψ k).nonneg]
  exact (mark_core hj hη hη' (hψ k)).total

variable (W : World ν η 𝒰 v)
include W

theorem magnet_near (ht : 0 < t) (ha : Leg t a) (h₀ : a ≠ 0) {ε : ℝ} (hε : 0 < ε) : 0 < magnet ν 𝒰 v a 0 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < t ∧ ∀ y, ‖y‖ ≤ ρ → |magnet ν 𝒰 v a y-magnet ν 𝒰 v a 0| ≤ ε*magnet ν 𝒰 v a 0 := by
  have hL := lawful W ht
  have h0 : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  have hp := hL.positive_A a 0 ha h₀ h0
  rw [leg_magnet W ha h0] at hp
  refine ⟨hp,?_⟩
  have hc := (hL.continuous_A a ha).continuousAt ((isOpen_lt continuous_norm continuous_const).mem_nhds h0)
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp hc (ε*magnet ν 𝒰 v a 0) (by positivity)
  refine ⟨min (ρ/2) (t/2),by positivity,(min_le_right _ _).trans_lt (by linarith only [ht]),fun y hy => ?_⟩
  have h₁ : ‖y‖ < t := hy.trans_lt ((min_le_right _ _).trans_lt (by linarith only [ht]))
  have h₂ := h (x := y) (by rw [dist_zero_right]; exact hy.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hρ])))
  rw [Real.dist_eq,leg_magnet W ha h₁,leg_magnet W ha h0] at h₂
  exact h₂.le

/-- The arms on small shells are the potential of the shell times the leg. -/
theorem arm_weight (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    (hS : Shell (limitField ν 𝒰 v t) t B C δ ψ) (ha : Leg t a) (h₀ : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∀ᶠ k in atTop,
      Local.mass (ψ k) ((limitField ν 𝒰 v t).w a 0) ≤ ENNReal.ofReal (α*((1+ε)*magnet ν 𝒰 v a 0)*weightOf ν v ψ k) ∧
        ENNReal.ofReal (α*((1-ε)*magnet ν 𝒰 v a 0)*weightOf ν v ψ k) ≤ Local.mass (ψ k) ((limitField ν 𝒰 v t).w a 0) := by
  have hη := W.pos
  have hη' := W.small
  obtain ⟨hA,ρ,hρ,hρt,h⟩ := magnet_near W ht ha h₀ hε
  filter_upwards [hS.small ρ hρ] with k hk
  have hn (y : Point 2) (hy : ψ k y ≠ 0) : y ≠ 0 := by
    obtain ⟨d,hd,hd'⟩ := (hS.mark k).away
    intro h
    have := hd' y hy
    rw [h,sub_zero,norm_zero] at this
    linarith only [this,hd]
  have p₁ : 0 ≤ α*((1+ε)*magnet ν 𝒰 v a 0) := by positivity
  have p₂ : 0 ≤ α*((1-ε)*magnet ν 𝒰 v a 0) := mul_nonneg hα.le (mul_nonneg (by linarith only [hε']) hA.le)
  rw [ENNReal.ofReal_mul p₁,ENNReal.ofReal_mul p₂,← weight_top hj hη hη' hS.mark k,← Local.mass_mul p₁,← Local.mass_mul p₂]
  constructor
  · refine Local.mass_le fun y hy => ?_
    have h₁ := (abs_le.mp (h y (hk y hy))).2
    have h₂ := core_nonneg hj hη hη' y
    rw [arm_magnet W hj h𝒰 hT a ht ((hk y hy).trans_lt hρt) (hn y hy)]
    have h₃ : magnet ν 𝒰 v a y ≤ (1+ε)*magnet ν 𝒰 v a 0 := by linarith only [h₁]
    have := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hα.le h₂)
    linarith only [this]
  · refine Local.mass_le fun y hy => ?_
    have h₁ := (abs_le.mp (h y (hk y hy))).1
    have h₂ := core_nonneg hj hη hη' y
    rw [arm_magnet W hj h𝒰 hT a ht ((hk y hy).trans_lt hρt) (hn y hy)]
    have h₃ : (1-ε)*magnet ν 𝒰 v a 0 ≤ magnet ν 𝒰 v a y := by linarith only [h₁]
    have := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hα.le h₂)
    linarith only [this]

/-- The potentials of the shells stay away from zero. -/
theorem weight_lower (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    (hS : Shell (limitField ν 𝒰 v t) t B C δ ψ) (hB : Leg t B) (h₀ : B ≠ 0) (hc : 0 < c₀)
    (low : ∀ k, ENNReal.ofReal c₀ ≤ Local.mass (ψ k) ((limitField ν 𝒰 v t).w B 0)) : ∃ g : ℝ, 0 < g ∧ ∀ᶠ k in atTop, g ≤ weightOf ν v ψ k := by
  have hA := (magnet_near W ht hB h₀ one_pos).1
  refine ⟨c₀/(α*((1+1/2)*magnet ν 𝒰 v B 0)),by positivity,?_⟩
  filter_upwards [arm_weight W hj h𝒰 hT hα ht hS hB h₀ (show (0:ℝ) < 1/2 by norm_num) (by norm_num)] with k hk
  have h₁ := (low k).trans hk.1
  have hw : 0 ≤ weightOf ν v ψ k := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁]

/-- On one side of the origin the mean mark of a small shell is the constant time. -/
theorem side_weight (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    {V : Ultrafilter ℕ} (S : Setting (limitField ν 𝒰 v t) t B C δ ψ V) (hc : 0 < c₀)
    (low : ∀ k, ENNReal.ofReal c₀ ≤ Local.mass (ψ k) ((limitField ν 𝒰 v t).w B 0)) (hb : Held t B δ b) (h₀ : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in (V:Filter ℕ), Local.mass (ψ k) ((limitField ν 𝒰 v t).n b b 0) ≤
      ENNReal.ofReal ((α^2*magnet ν 𝒰 v b 0^2+ε)*weightOf ν v ψ k) := by
  have hA := (magnet_near W ht hb.leg h₀ one_pos).1
  let A := magnet ν 𝒰 v b 0
  have hJ : (limitField ν 𝒰 v t).J b b 0 = α*A^2 := pair_magnet hT ht
  obtain ⟨c,hc₁,ho,hi,_⟩ := S.mean hb h₀ (by rw [hJ]; positivity)
  obtain ⟨g,hg,hw⟩ := weight_lower W hj h𝒰 hT hα ht S.shell S.master S.nonzero hc low
  have h0 : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  let e₁ := min (1/2) (ε/(2*(α^2*A^2+1)))
  have he₁ : 0 < e₁ := by positivity
  have he₁' : e₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let e₂ := ε*g/(2*(α*A^2+1))
  have he₂ : 0 < e₂ := by positivity
  filter_upwards [Metric.tendsto_nhds.mp ho e₂ he₂,Metric.tendsto_nhds.mp hi e₂ he₂,S.free hw,
    S.free (arm_weight W hj h𝒰 hT hα ht S.shell hb.leg h₀ he₁ he₁')] with k h₁ h₂ h₃ h₄
  have hw₀ : 0 ≤ weightOf ν v ψ k := hg.le.trans h₃
  rw [Real.dist_eq] at h₁ h₂
  have h₅ : Local.outer (limitField ν 𝒰 v t) ψ b k ≤ α*(1+e₁)*weightOf ν v ψ k := by
    change (Local.mass (ψ k) ((limitField ν 𝒰 v t).w b 0)).toReal/(limitField ν 𝒰 v t).A b 0 ≤ _
    rw [leg_magnet W hb.leg h0,div_le_iff₀ hA]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₄.1).trans_eq ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have h₆ := (abs_lt.mp h₁).1
  have h₇ := (abs_lt.mp h₂).2
  rw [hJ] at h₇
  have hin : Local.inner (limitField ν 𝒰 v t) ψ b b k ≤ (α^2*A^2+ε)*weightOf ν v ψ k := by
    have k₁ : c ≤ α*(1+e₁)*weightOf ν v ψ k+e₂ := by linarith only [h₅,h₆]
    have k₂ := mul_le_mul_of_nonneg_right k₁ (show 0 ≤ α*A^2 by positivity)
    have k₃ : e₁*(α^2*A^2+1) ≤ ε/2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1/2) (ε/(2*(α^2*A^2+1)))) (show 0 ≤ α^2*A^2+1 by positivity)
      refine this.trans_eq ?_
      field_simp
    have k₄ : e₂*(α*A^2+1) = ε*g/2 := by simp only [e₂]; field_simp
    have k₅ : ε*g ≤ ε*weightOf ν v ψ k := mul_le_mul_of_nonneg_left h₃ hε.le
    have k₆ := mul_le_mul_of_nonneg_right k₃ hw₀
    have k₇ : 0 ≤ e₁*weightOf ν v ψ k := by positivity
    nlinarith only [h₇,k₂,k₄,k₅,k₆,k₇]
  have hf := S.cross_top hb.leg hb.leg k
  rw [← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal hin

omit W in
theorem double_left {K : Type*} (T : Finset K) {χ : K → Point 2 → ℝ} {u : K → ℝ} {ω : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hχ : ∀ k, 0 ≤ χ k) (hc : ∀ k, Continuous (χ k)) (hω : Continuous ω) (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) :
    double (∑ k ∈ T, u k • χ k) ω H = ∑ k ∈ T, ENNReal.ofReal (u k)*double (χ k) ω H := by
  have hm := Local.measurable_mass hω hH
  simp only [double,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have s := lintegral_finsetSum (μ := volume) T (f := fun k y => ENNReal.ofReal (u k)*(ENNReal.ofReal (χ k y)*Local.mass ω (H y)))
    fun k _ => (((hc k).measurable.ennreal_ofReal).mul hm).const_mul _
  rw [← s]
  refine lintegral_congr fun y => ?_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hu k) (hχ k y),Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.ofReal_mul (hu k),mul_assoc]

omit W in
theorem double_mix {K : Type*} (T : Finset K) {χ : K → Point 2 → ℝ} {u : K → ℝ} {G : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hχ : ∀ k, 0 ≤ χ k) (hc : ∀ k, Continuous (χ k)) (hG : ∀ k, Continuous fun y => χ k y*G y) (hG₀ : ∀ y, 0 ≤ G y)
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) :
    double (∑ k ∈ T, u k • χ k) (fun y => (∑ k ∈ T, u k • χ k) y*G y) H =
      ∑ k ∈ T, ∑ l ∈ T, ENNReal.ofReal (u k*u l)*double (χ k) (fun y => χ l y*G y) H := by
  have e : (fun y => (∑ k ∈ T, u k • χ k) y*G y) = ∑ k ∈ T, u k • fun y => χ k y*G y := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  have hs : Continuous (∑ k ∈ T, u k • fun y => χ k y*G y) := by
    have h : (∑ k ∈ T, u k • fun y => χ k y*G y) = fun a => ∑ k ∈ T, (u k • fun y => χ k y*G y) a := funext fun a => Finset.sum_apply a T _
    rw [h]
    exact continuous_finsetSum _ fun k _ => (hG k).const_smul _
  have hH' : Measurable fun p : Point 2 × Point 2 => H p.2 p.1 := hH.comp measurable_swap
  rw [e,double_left T hu hχ hc hs hH]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Local.double_swap (hc k) hs hH,double_left T hu (fun l y => mul_nonneg (hχ l y) (hG₀ y)) hG (hc k) hH',Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_mul (hu k),mul_assoc,Local.double_swap (hc k) (hG l) hH]

/-- A mixture of sparse shells on which two marks before the origin have the mass of a constant time. -/
theorem exists_mixture (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    (S : ∀ V : Ultrafilter ℕ, (V:Filter ℕ) ≤ atTop → Setting (limitField ν 𝒰 v t) t B C δ ψ V) (hc : 0 < c₀)
    (low : ∀ k, ENNReal.ofReal c₀ ≤ Local.mass (ψ k) ((limitField ν 𝒰 v t).w B 0)) (hb : Held t B δ b) (h₀ : b ≠ 0) :
    ∃ g : ℝ, 0 < g ∧ ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (k : ℕ → ℕ) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) ∧
      ∑ i ∈ Finset.range m, u i*weightOf ν v ψ (k i) = 1 ∧ ∑ i ∈ Finset.range m, u i ≤ 1/g ∧ (∀ i y, ψ (k i) y ≠ 0 → ‖y‖ ≤ ρ) ∧
        2*double (∑ i ∈ Finset.range m, u i • ψ (k i)) (fun y => (∑ i ∈ Finset.range m, u i • ψ (k i)) y*core ν v y)
          ((limitField ν 𝒰 v t).n b b) ≤ ENNReal.ofReal (α^2*magnet ν 𝒰 v b 0^2+ε) := by
  classical
  have hη := W.pos
  have hη' := W.small
  let V : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hV : (V:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have S₀ := S V hV
  have hSh := S₀.shell
  obtain ⟨g,hg,hw⟩ := weight_lower W hj h𝒰 hT hα ht hSh S₀.master S₀.nonzero hc low
  refine ⟨g,hg,fun ρ hρ ε hε => ?_⟩
  let A := magnet ν 𝒰 v b 0
  let n := (limitField ν 𝒰 v t).n b b
  let w := weightOf ν v ψ
  have hC := hSh.bound
  obtain ⟨D,hD,_,hh⟩ := hb.shift
  let D₀ := D^2*C/g
  have hD₀ : 0 ≤ D₀ := by positivity
  let s := 1+1/g+1/g^2
  have hs : 0 < s := by positivity
  let e := ε/(2*s)
  have he : 0 < e := by positivity
  have hes : e*s = ε/2 := by simp only [e]; field_simp
  obtain ⟨m,hm⟩ := exists_nat_gt (4*D₀/ε)
  have hm₀ : (0:ℝ) < m := (by positivity : 0 ≤ 4*D₀/ε).trans_lt hm
  have hmD : 2*D₀/m ≤ ε/2 := by
    rw [div_lt_iff₀ hε] at hm
    rw [div_le_iff₀ hm₀]
    linarith only [hm]
  let P (k : ℕ) : Prop := g ≤ w k ∧ (∀ y, ψ k y ≠ 0 → ‖y‖ ≤ ρ) ∧ Local.mass (ψ k) (n 0) ≤ ENNReal.ofReal ((α^2*A^2+e)*w k)
  let R (i j : ℕ) : Prop := double (ψ i) (fun y => ψ j y*core ν v y) n ≤ ENNReal.ofReal (((α^2*A^2+e)*w i+e)*w j) ∧
    double (ψ j) (fun y => ψ i y*core ν v y) n ≤ ENNReal.ofReal e
  have hP : ∀ᶠ k in (V:Filter ℕ), P k := by
    filter_upwards [hV hw,hV (hSh.small ρ hρ),side_weight W hj h𝒰 hT hα ht S₀ hc low hb h₀ he] with k h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  have hR (i : ℕ) (hi : P i) : ∀ᶠ j in atTop, R i j := by
    obtain ⟨r₁,hr₁,k₁⟩ := outer_first W hj ht hb.leg (hSh.mark i) he
    obtain ⟨r₂,M,hr₂,hM,k₂⟩ := inner_first W hj ht hb.leg (hSh.mark i)
    have hl : Tendsto (fun k => (∫⁻ y, ENNReal.ofReal (ψ k y))*M) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := M) hSh.light (.inr hM)
      rwa [zero_mul] at this
    filter_upwards [hSh.small r₁ hr₁,hSh.small r₂ hr₂,hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with j h₁ h₂ h₃
    refine ⟨(k₁ (ψ j) (hSh.mark j) h₁).trans ?_,(k₂ (ψ j) h₂).trans h₃.le⟩
    have wj : 0 ≤ w j := ENNReal.toReal_nonneg
    have wi : 0 ≤ w i := hg.le.trans hi.1
    rw [weight_top hj hη hη' hSh.mark j,mul_comm,ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_add (by positivity) he.le]
    exact add_le_add_left hi.2.2 _
  obtain ⟨k,hk,hkk⟩ := exists_seq_of_forall_finset_exists P R fun T hT => by
    have h₁ : ∀ᶠ j in (V:Filter ℕ), ∀ i ∈ T, R i j := (eventually_all_finset T).mpr fun i hi => hV (hR i (hT i hi))
    exact (hP.and h₁).exists
  let u (i : ℕ) : ℝ := 1/(m*w (k i))
  have wp (i : ℕ) : 0 < w (k i) := hg.trans_le (hk i).1
  have hu (i : ℕ) : 0 ≤ u i := by have := wp i; positivity
  have hug (i : ℕ) : u i ≤ 1/(m*g) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hk i).1 hm₀.le)
  refine ⟨m,k,u,hu,?_,?_,fun i => (hk i).2.1,?_⟩
  · have h (i : ℕ) : u i*w (k i) = 1/m := by have := (wp i).ne'; simp only [u]; field_simp
    calc ∑ i ∈ Finset.range m, u i*w (k i) = ∑ _i ∈ Finset.range m, 1/(m:ℝ) := Finset.sum_congr rfl fun i _ => h i
      _ = 1 := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp
  · refine (Finset.sum_le_sum fun i _ => hug i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  -- the bounds for the pairs of shells
  let q (i j : ℕ) : ℝ := if i < j then ((α^2*A^2+e)*w (k i)+e)*w (k j) else if j < i then e else w (k i)*(D^2*C)
  have hq₀ (i j : ℕ) : 0 ≤ q i j := by
    have := wp i
    have := wp j
    simp only [q]
    split_ifs <;> positivity
  have hq (i j : ℕ) : double (ψ (k i)) (fun y => ψ (k j) y*core ν v y) n ≤ ENNReal.ofReal (q i j) := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [q,ite_eq_left h]
      exact (hkk i j h).1
    · subst h
      simp only [q,lt_irrefl,ite_false]
      refine (same_shell W hj ht S₀.master hb.leg (hSh.round (k i)) hD hh S₀.half).trans_eq ?_
      rw [weight_top hj hη hη' hSh.mark,← ENNReal.ofReal_mul (wp i).le]
    · simp only [q,ite_eq_left h,ite_eq_right h.not_gt]
      exact (hkk j i h).2
  let B₀ := α^2*A^2+ε/2
  have hsym (i j : ℕ) : u i*u j*q i j+u j*u i*q j i ≤ 1/(m:ℝ)^2*(B₀+if i = j then 2*D₀ else 0) := by
    have main {i j : ℕ} (h : i < j) : u i*u j*q i j+u j*u i*q j i ≤ 1/(m:ℝ)^2*B₀ := by
      have wi := wp i
      have wj := wp j
      simp only [q,ite_eq_left h,ite_eq_right h.not_gt]
      have e₁ : u i*u j*(((α^2*A^2+e)*w (k i)+e)*w (k j))+u j*u i*e = 1/(m:ℝ)^2*(α^2*A^2+e*(1+1/w (k i)+1/(w (k i)*w (k j)))) := by
        simp only [u]; field_simp; ring
      rw [e₁]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
      rw [← hes]
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right (one_div_le_one_div_of_le hg (hk i).1) _) ?_) he.le
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]
      exact mul_le_mul (hk i).1 (hk j).1 hg.le wi.le
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne,add_zero]
      exact main h
    · subst h
      have wi := wp i
      simp only [q,lt_irrefl,ite_false,ite_true]
      have e₁ : u i*u i*(w (k i)*(D^2*C))+u i*u i*(w (k i)*(D^2*C)) = 1/(m:ℝ)^2*(2*(D^2*C/w (k i))) := by
        simp only [u]; field_simp; ring
      rw [e₁]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h₁ : D^2*C/w (k i) ≤ D₀ := div_le_div_of_nonneg_left (by positivity) hg (hk i).1
      have h₂ : 0 ≤ B₀ := by positivity
      linarith only [h₁,h₂]
    · rw [ite_eq_right h.ne',add_zero,add_comm]
      exact main h
  have hsum : 2*∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, u i*u j*q i j ≤ α^2*A^2+ε := by
    have h₁ : 2*∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, u i*u j*q i j =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (u i*u j*q i j+u j*u i*q j i) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => u j*u i*q j i),two_mul]
    rw [h₁]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsym i j).trans ?_
    have h₂ : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, 1/(m:ℝ)^2*(B₀+if i = j then 2*D₀ else 0) = B₀+2*D₀/m := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have h₃ : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if i = j then 2*D₀ else 0) = m*(2*D₀) := by
        have (i : ℕ) (hi : i ∈ Finset.range m) : ∑ j ∈ Finset.range m, (if i = j then 2*D₀ else 0) = 2*D₀ := by
          rw [Finset.sum_ite_eq,ite_eq_left hi]
        rw [Finset.sum_congr rfl this,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [h₃]
      field_simp
    rw [h₂]
    simp only [B₀]
    linarith only [hmD]
  rw [double_mix (Finset.range m) hu (fun i => (hSh.mark _).nonneg) (fun i => (hSh.mark _).continuous)
    (fun i => (mark_core hj hη hη' (hSh.mark _)).continuous) (core_nonneg hj hη hη') (field_n_measurable W hb.leg hb.leg)]
  have hbound : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ENNReal.ofReal (u i*u j)*double (ψ (k i)) (fun y => ψ (k j) y*core ν v y) n ≤
      ENNReal.ofReal (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, u i*u j*q i j) := by
    have p (i j : ℕ) : 0 ≤ u i*u j*q i j := mul_nonneg (mul_nonneg (hu i) (hu j)) (hq₀ i j)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => p i j]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => p i j]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hu i) (hu j))]
    exact mul_le_mul_right (hq i j) _
  refine (mul_le_mul_right hbound 2).trans ?_
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2,← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
