module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Region

/-! Identifying the first mark with the endpoint inside the open
ball. The limiting comparison table does not retain the finite
graph error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Threshold
open Long.Cone.Full hiding Inner pass square table unit_window identify
open Long.Cone.Flow (ordered)
open Harmonic (Limit.Joint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α : ℝ} {v : ℕ → ℕ} {M B : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U g : Space → ℝ} {l s : ℝ}

theorem Carried.punch (hC : Carried ν v 𝒰 S U k) : Carried ν v 𝒰 S (punch U) k :=
  ⟨hC.1,fun L f hL hw hf => by simpa only [ordered_punch] using hC.2 L f hL hw hf⟩

theorem Inner.punch (hI : Inner ν v 𝒰 S U α) : Inner ν v 𝒰 S (punch U) α :=
  fun L a b h₁ h₂ hw ha hb => by simpa only [joined_punch] using hI L a b h₁ h₂ hw ha hb

theorem table (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hM : 16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hX : ∀ᶠ i in 𝒰, (S i).Bounds ν (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) (hg : Window g 7) (hg' : ∀ x, g x ≤ 1)
    (hl : 1/2 ≤ l) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ c₂ c₃ Y₀ X₀ X₁ X₂ X₃ : ℝ, Table (∫ x, g x ∂h₀) (∫ x, g x ∂k) (k.real Set.univ) l s
      c₂ c₃ Y₀ X₀ X₁ X₂ X₃ := by
  let U := punch (potential α (green ν v))
  have hU : Core U := core_green h hη hη' hα
  have hC := Carried.punch hC
  have : IsFiniteMeasure k := hC.1
  have hh₁ : h₀ Set.univ ≤ 1 := hE.1
  have : IsFiniteMeasure h₀ := ⟨hh₁.trans_lt ENNReal.one_lt_top⟩
  have hR : 0 ≤ k.real Set.univ := measureReal_nonneg
  obtain ⟨β,hβ,hb⟩ := Metric.uniformContinuous_iff.mp hg.uniform s hs
  let ε := min s (β/2)
  have hε : 0 < ε := lt_min hs (half_pos hβ)
  obtain ⟨ζ,hζ,⟨ρ,hρ,hhol⟩,h1,h2,h2',h3⟩ := hU.clock hε
  have hεs : ε ≤ s := min_le_left ..
  have hζ₁ : Window ζ 1 := hζ.widen (hεs.trans hs')
  obtain ⟨C,hC₁,hcap⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 → pot U ζ y ≤ C := by
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Space) 1).bddAbove_image (hU.pot_continuous hζ).continuousOn
    exact ⟨|K|+1,le_add_of_nonneg_left (abs_nonneg K),fun y hy =>
      (hK ⟨y,mem_closedBall_zero_iff.mpr hy,rfl⟩).trans ((le_abs_self K).trans (by linarith))⟩
  have hT : Tuned U ζ ρ C := ⟨hU,hζ₁,hρ,hhol,hcap,hC₁⟩
  have hC₀ := zero_lt_one.trans_le hC₁
  obtain ⟨ρ',hρ',hpass⟩ := pass h hη.le hα hM h𝒰 hS hX hE hC (Free.punch hF) (Inner.punch hI) hs
  obtain ⟨r,J,j,m,hJ,hj,hm,_,hlow,hsmall,hκ,hch⟩ := choice (l := l) (s := s/C^2) h hη hη' hα hT h1 hl hρ'
    (by positivity) hg.nonneg hg'
  obtain ⟨τ,⟨⟨⟨⟨⟨⟨hfr,hτ⟩,hk₀⟩,hh₀⟩,s₁⟩,s₂⟩,s₃⟩⟩ := (((((hch.and self_mem_nhdsWithin).and
    (blend_cell (k := k) hg hg' hs)).and (blend_cell (k := h₀) hg hg' hs)).and (hT.sum_one hs)).and
      (hT.sum_two hs)).and (hT.sum_three hs) |>.exists
  have hτ₀ : 0 < τ := hτ
  obtain ⟨N,hN⟩ := exists_nat_ge (10/τ)
  have hN : (10:ℝ) ≤ N*τ := (div_le_iff₀ hτ₀).mp hN
  obtain ⟨hD,hti⟩ := hfr N
  let ω := cell τ
  have hω : Window ω 1 := hD.terminal
  have hωc := hU.pot_continuous hω
  have hωn := hU.pot_nonneg hω.nonneg
  let H₁ : Space → ℝ := fun x => ζ x * pot U ω x
  let H₂ : Space → ℝ := fun x => ζ x * chained U ζ (pot U ω) x
  let H₃ : Space → ℝ := fun x => ζ x * chained U ζ (chained U ζ (pot U ω)) x
  have hzc := hU.chained_continuous hζ₁ hωc hωn
  have hzn := hU.chained_nonneg hζ₁ hωc hωn
  have w₁ : Window H₁ 1 := Core.times hζ₁ hωc hωn
  have w₂ : Window H₂ 1 := Core.times hζ₁ hzc hzn
  have w₃ : Window H₃ 1 := Core.times hζ₁ (hU.chained_continuous hζ₁ hzc hzn) (hU.chained_nonneg hζ₁ hzc hzn)
  let c₂ := chained U ζ (pot U ζ) 0
  let c₃ := chained U ζ (chained U ζ (pot U ζ)) 0
  have hzz := hU.pot_continuous hζ₁
  have hzz' := hU.pot_nonneg hζ₁.nonneg
  have n₂ : 0 ≤ c₂ := hU.chained_nonneg hζ₁ hzz hzz' 0
  have n₃ : 0 ≤ c₃ := hU.chained_nonneg hζ₁ (hU.chained_continuous hζ₁ hzz hzz') (hU.chained_nonneg hζ₁ hzz hzz') 0
  have hnear (f : Space → ℝ) (x y : Space) (hh : ζ (x-y) * f (x-y) ≠ 0) : |g y-g x| ≤ s := by
    have hn : ‖x-y‖ ≤ ε := by
      by_contra! hn
      exact hh (by rw [hζ.outside _ hn,zero_mul])
    refine (hb (a := y) (b := x) ?_).le
    rw [dist_comm,dist_eq_norm]
    linarith [hn.trans (min_le_right ..)]
  let X (H : Space → ℝ) := ∑ n ∈ box N, g (grid τ n) * at_centre k (grid τ n) H
  let K := ∫ x, g x ∂k
  have b₁ : |X H₁-1*K| ≤ (s*(1+s)+s)*k.real Set.univ :=
    blend w₁ hg hg' zero_le_one hs.le hs.le (fun x hx => by have := s₁ N hN x hx; rwa [h1] at this) (hnear _)
  have b₂ : |X H₂-c₂*K| ≤ (s*(c₂+s)+s)*k.real Set.univ := blend w₂ hg hg' n₂ hs.le hs.le (s₂ N hN) (hnear _)
  have b₃ : |X H₃-c₃*K| ≤ (s*(c₃+s)+s)*k.real Set.univ := blend w₃ hg hg' n₃ hs.le hs.le (s₃ N hN) (hnear _)
  have herr {c : ℝ} (hc : c ≤ 1) : (s*(c+s)+s)*k.real Set.univ ≤ 3*s*k.real Set.univ :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hs,hs',hc]) hR
  have hhR : h₀.real Set.univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hfull (F : Site → ℝ) : ∑ n ∈ centres τ N, g (grid τ n) * F n = ∑ n ∈ box N, g (grid τ n) * F n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hc => ?_
    rw [hg.outside _ (not_le.mp fun hh => hc (Finset.mem_filter.mpr ⟨hn,hh⟩)),zero_mul]
  have hXn {H : Space → ℝ} (hH : ∀ x, 0 ≤ H x) : 0 ≤ X H :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hg.nonneg _) (centre_nonneg hH _)
  let Y₀ := ∑ n ∈ box N, g (grid τ n) * at_centre h₀ (grid τ n) ω
  refine ⟨c₂,c₃,Y₀,X ω,X H₁,X H₂,X H₃,?_,hk₀ N hN,?_,b₂.trans (herr (by linarith)),b₃.trans (herr (by linarith)),
    by linarith,by linarith,by linarith,hXn hω.nonneg,hXn w₁.nonneg,?_,?_⟩
  · exact (hh₀ N hN).trans (mul_le_of_le_one_right hs.le hhR)
  · rw [one_mul] at b₁
    exact b₁.trans (herr le_rfl)
  · have hsq : 0 ≤ ∑ n ∈ centres τ N, g (grid τ n) * (at_centre h₀ (grid τ n) ω -
        2*at_centre k (grid τ n) H₁ + 2*at_centre k (grid τ n) H₂) := by
      refine Finset.sum_nonneg fun n hn => mul_nonneg (hg.nonneg _) ?_
      have hq := square hS hE hC (shift_seven hω hD.centre hn) (shift_seven hζ₁ hD.centre hn)
      rw [target_none,target_one,target_two] at hq
      change 0 ≤ at_centre h₀ (grid τ n) ω - 2*at_centre k (grid τ n) H₁ +
        (at_centre k (grid τ n) H₂ + at_centre k (grid τ n) H₂) at hq
      linarith only [hq]
    rw [hfull fun n => at_centre h₀ (grid τ n) ω - 2*at_centre k (grid τ n) H₁ + 2*at_centre k (grid τ n) H₂] at hsq
    refine hsq.trans_eq ?_
    simp only [Y₀,X,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  · have hin := hpass hD
    have hlo : ∑ i ∈ centres τ N, g (grid τ i) * lowerRead (target h₀ k U) l (shift (grid τ i) ω)
        (shift (grid τ i) ζ) = Y₀ - (2+2*l)*X H₁ + 2*(1+4*l)*X H₂ - 12*l*X H₃ := by
      simp only [lower_value]
      rw [hfull fun n => at_centre h₀ (grid τ n) ω - (2+2*l)*at_centre k (grid τ n) H₁ +
        2*(1+4*l)*at_centre k (grid τ n) H₂ - 12*l*at_centre k (grid τ n) H₃]
      simp only [Y₀,X,Finset.mul_sum]
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hup : ∑ i ∈ centres τ N, g (grid τ i) * upperRead (target h₀ k U) l (shift (grid τ i) ω)
        (shift (grid τ i) (tent r)) (shift (grid τ i) ζ) ≤ (Real.exp (-(l/2))+4)*(J*X ω) - 8*(j*X H₁) +
          8*(m*C^2*X ω + m*C*X H₁ + J*X H₂) := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU.upper_value hω hζ₁ hκ hm hC₀.le
        hti.high hti.low hti.far hcap l (grid τ i)) (hg.nonneg _)).trans_eq ?_
      rw [hfull fun n => (Real.exp (-(l/2))+4)*(J*at_centre k (grid τ n) ω) -
        8*(j*at_centre k (grid τ n) H₁) + 8*(m*C^2*at_centre k (grid τ n) ω +
          m*C*at_centre k (grid τ n) H₁ + J*at_centre k (grid τ n) H₂)]
      simp only [X,Finset.mul_sum]
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    change ∑ i ∈ centres τ N, g (grid τ i) * lowerRead (target h₀ k U) l (shift (grid τ i) ω)
      (shift (grid τ i) ζ) ≤ 2/J * _ + s at hin
    rw [hlo] at hin
    refine hin.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hup (by positivity)).trans ?_) s)
    have p₀ := hXn hω.nonneg
    have p₁ := hXn w₁.nonneg
    have he : 2/J * ((Real.exp (-(l/2))+4)*(J*X ω) - 8*(j*X H₁) + 8*(m*C^2*X ω + m*C*X H₁ + J*X H₂)) =
        2*(Real.exp (-(l/2))+4)*X ω - 16*(j/J)*X H₁ + 16*(m/J*C^2*X ω + m/J*C*X H₁) + 16*X H₂ := by
      field_simp
      ring
    have hC₂ : 1 ≤ C^2 := one_le_pow₀ hC₁
    have q₁ : 1-s ≤ j/J := by
      rw [le_div_iff₀ hJ]
      refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (div_le_self hs.le hC₂) 1) hJ.le).trans hlow
    have q₂ : m/J*C^2 ≤ s := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hJ]
      refine (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq ?_
      field_simp
    have q₃ : m/J*C ≤ s := by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans q₂
      nlinarith only [hC₁]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right q₁ p₁,mul_le_mul_of_nonneg_right q₂ p₀,
      mul_le_mul_of_nonneg_right q₃ p₁]

variable {f : Space → ℝ}

theorem unit_window (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hM : 16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hX : ∀ᶠ i in 𝒰, (S i).Bounds ν (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) (hf : Window f 7) (hf' : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂k = ∫ x, f x ∂h₀ := by
  have := hC.1
  let R := k.real Set.univ
  have hK : 0 ≤ ∫ x, f x ∂k := integral_nonneg hf.nonneg
  have hR : ∫ x, f x ∂k ≤ R := by
    refine (integral_mono (hf.integrable_measure k) (integrable_const 1) hf').trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_one]
  have hR₀ : 0 ≤ R := hK.trans hR
  have ht {l s : ℝ} (hl : 1/2 ≤ l) (hs : 0 < s) (hs' : s ≤ 1) :=
    table h hη hη' hα hM h𝒰 hS hX hE hC hF hI hf hf' hl hs hs'
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · have hA : 0 < 1+13*R := by positivity
    obtain ⟨_,_,_,_,_,_,_,hT⟩ := ht (l := 1) (s := min 1 (ε/(1+13*R))) (by norm_num) (by positivity) (min_le_left ..)
    refine (hT.below (by positivity) hK hR).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) hA.le).trans_eq (div_mul_cancel₀ _ hA.ne')
  · obtain ⟨l,hl,he⟩ : ∃ l : ℝ, 1/2 ≤ l ∧ 2*Real.exp (-(l/2))*R ≤ ε/2 := by
      have hz : Tendsto (fun l : ℝ => 2*Real.exp (-(l/2))*R) atTop (𝓝 (2*0*R)) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul 2).mul_const R
      rw [mul_zero,zero_mul] at hz
      obtain ⟨l,hl,he⟩ := ((eventually_ge_atTop (1/2)).and (hz.eventually_le_const (half_pos hε))).exists
      exact ⟨l,hl,he⟩
    have hA : 0 < 2+R*(300+80*l) := by positivity
    obtain ⟨_,_,_,_,_,_,_,hT⟩ := ht (l := l) (s := min 1 (ε/2/(2+R*(300+80*l)))) hl (by positivity) (min_le_left ..)
    have hu := hT.above hl (by positivity) (min_le_left ..) hK hR
    have hb := (mul_le_mul_of_nonneg_right (min_le_right 1 (ε/2/(2+R*(300+80*l)))) hA.le).trans_eq
      (div_mul_cancel₀ _ hA.ne')
    linarith only [hu,hb,he]

/-- The first mark is read by the law of the terminal vertex. -/
theorem identify (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hM : 16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hX : ∀ᶠ i in 𝒰, (S i).Bounds ν (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) (hf : Window f 7) :
    ∫ x, f x ∂k = ∫ x, f x ∂h₀ := by
  obtain ⟨C,hC₀,hc⟩ := hf.capped
  have hw := hf.mul_const (inv_nonneg.mpr hC₀.le)
  have he := unit_window h hη hη' hα hM h𝒰 hS hX hE hC hF hI hw fun x => by
    rw [inv_mul_le_iff₀ hC₀,mul_one]
    exact hc x
  rw [integral_const_mul,integral_const_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero hC₀.ne') he

theorem restricted (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hM : 16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hX : ∀ᶠ i in 𝒰, (S i).Bounds ν (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) :
    k.restrict (Metric.ball 0 7) = h₀.restrict (Metric.ball 0 7) := by
  have := hC.1
  have : IsFiniteMeasure h₀ := ⟨hE.1.trans_lt ENNReal.one_lt_top⟩
  exact windows_eq fun _ hf => identify h hη hη' hα hM h𝒰 hS hX hE hC hF hI hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
