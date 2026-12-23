module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Base

/-! The form of one mark at every base site. The inequality of the site argument holds at sites arbitrarily close to a given one. The leg, the arm and the crossed mark are continuous in the site, and the pair of arms is lower semicontinuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ χ : Point 2 → ℝ} {x y z : Point 2}

/-- Lower semicontinuity of the mass of two marks. -/
theorem double_fatou (hψ : Continuous ψ) (hχ : Continuous χ) {H : ℕ → Point 2 → Point 2 → ℝ} {H₀ : Point 2 → Point 2 → ℝ}
    (hm : ∀ k, Measurable fun p : Point 2 × Point 2 => H k p.1 p.2)
    (hm₀ : Measurable fun p : Point 2 × Point 2 => H₀ p.1 p.2)
    (hl : ∀ y z, ψ y ≠ 0 → χ z ≠ 0 → y ≠ z → Tendsto (fun k => H k y z) atTop (𝓝 (H₀ y z)))
    {B : ℕ → ℝ≥0∞} {B₀ : ℝ≥0∞} (hB : Tendsto B atTop (𝓝 B₀)) (hb : ∀ᶠ k in atTop, double ψ χ (H k) ≤ B k) :
    double ψ χ H₀ ≤ B₀ := by
  let f : ℕ → Point 2 × Point 2 → ℝ≥0∞ := fun k p =>
    ENNReal.ofReal (ψ p.1)*(ENNReal.ofReal (χ p.2)*ENNReal.ofReal (H k p.1 p.2))
  have hf (k : ℕ) : Measurable (f k) := (hψ.measurable.comp measurable_fst).ennreal_ofReal.mul
    ((hχ.measurable.comp measurable_snd).ennreal_ofReal.mul (hm k).ennreal_ofReal)
  have e : ∀ᵐ p : Point 2 × Point 2 ∂volume.prod volume,
      ENNReal.ofReal (ψ p.1)*(ENNReal.ofReal (χ p.2)*ENNReal.ofReal (H₀ p.1 p.2)) = liminf (fun k => f k p) atTop := by
    filter_upwards [ae_off_diagonal] with p hp
    by_cases h₁ : ψ p.1 = 0
    · simp only [f,h₁,ENNReal.ofReal_zero,zero_mul,liminf_const]
    by_cases h₂ : χ p.2 = 0
    · simp only [f,h₂,ENNReal.ofReal_zero,zero_mul,mul_zero,liminf_const]
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hl p.1 p.2 h₁ h₂ hp)
    exact ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top))
      (.inr ENNReal.ofReal_ne_top)).liminf_eq).symm
  rw [double_product hψ hχ hm₀,lintegral_congr_ae e]
  refine (lintegral_liminf_le hf).trans ((liminf_le_liminf (hb.mono fun k hk => ?_)).trans_eq hB.liminf_eq)
  rwa [double_product hψ hχ (hm k)] at hk

/-- The inequality of one mark passes to the limit when the mass of two arms is lower semicontinuous. -/
theorem pass {A m n J S : ℕ → ℝ} {A₀ m₀ n₀ J₀ : ℝ} {D : ℝ≥0∞} (hA : Tendsto A atTop (𝓝 A₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hn : Tendsto n atTop (𝓝 n₀)) (hJ : Tendsto J atTop (𝓝 J₀)) (hpos : 0 < A₀) (hS : ∀ k, 0 ≤ S k)
    (h : ∀ k, A k^2*S k-2*A k*m k*n k+J k*m k^2 ≤ 0)
    (hF : ∀ (B : ℕ → ℝ) (B₀ : ℝ), Tendsto B atTop (𝓝 B₀) → (∀ᶠ k in atTop, S k ≤ B k) → D ≤ ENNReal.ofReal B₀) :
    D ≠ ⊤ ∧ A₀^2*D.toReal-2*A₀*m₀*n₀+J₀*m₀^2 ≤ 0 := by
  have hB := ((((hA.const_mul 2).mul hm).mul hn).sub (hJ.mul (hm.pow 2))).div (hA.pow 2) (pow_ne_zero 2 hpos.ne')
  have hev : ∀ᶠ k in atTop, S k ≤ (2*A k*m k*n k-J k*m k^2)/A k^2 := by
    filter_upwards [hA.eventually (lt_mem_nhds hpos)] with k hk
    rw [le_div_iff₀ (pow_pos hk 2)]
    linarith only [h k]
  have hD := hF _ _ hB hev
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD,?_⟩
  have h' := ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto hB (hev.mono fun k hk => (hS k).trans hk)) hD
  rw [le_div_iff₀ (pow_pos hpos 2)] at h'
  linarith only [h']

variable (W : World ν η U v)
include W

theorem continuous_field_s (ha : Leg t a) (hb : Leg t b) :
    ContinuousOn (fun p : Point 2 × Point 2 × Point 2 => (limitField ν U v t).s a b p.1 p.2.1 p.2.2)
      {p | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} :=
  ((continuous_both W ha hb).div_const 16).congr fun _ hp =>
    field_s hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2

theorem field_s_limit (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    {X : ℕ → Point 2} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun k => (limitField ν U v t).s b b (X k) y z) atTop (𝓝 ((limitField ν U v t).s b b x y z)) := by
  have hc := continuous_field_s W hb hb
  generalize (limitField ν U v t).s b b = f at hc ⊢
  have hp : ((x,y,z) : Point 2 × Point 2 × Point 2) ∈ {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧
      ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} := ⟨hx,hy,hz,h₁,h₂,h₃⟩
  have h := (hc.continuousAt (three_open.mem_nhds hp)).tendsto
  have hq : Tendsto (fun k => (X k,y,z)) atTop (𝓝 (x,y,z)) := hX.prodMk_nhds tendsto_const_nhds
  exact h.comp hq

/-- The mass of two arms is lower semicontinuous in the base site. -/
theorem both_fatou (hb : Leg t b) (hψ : ∀ X, ‖X-x‖ ≤ δ → Around r δ X ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < r)
    {X : ℕ → Point 2} (hX : Tendsto X atTop (𝓝 x)) (hs : ∀ k, ‖X k-x‖ ≤ δ ∧ ‖X k‖ ≤ r) {B : ℕ → ℝ} {B₀ : ℝ}
    (hB : Tendsto B atTop (𝓝 B₀)) (h : ∀ᶠ k in atTop, bothMass ν U v ψ b (X k)/16 ≤ B k) :
    double ψ ψ ((limitField ν U v t).s b b x) ≤ ENNReal.ofReal B₀ := by
  have hψx := hψ x (by rw [sub_self,norm_zero]; exact hδ.le)
  have hm (y : Point 2) : Measurable fun p : Point 2 × Point 2 => (limitField ν U v t).s b b y p.1 p.2 :=
    (field_s_measurable W hb hb).comp (measurable_const.prodMk measurable_id)
  have hd (k : ℕ) := both_mass W hb (hψ _ (hs k).1) hr hδ ((hs k).2.trans_lt hr)
  have hl (y z : Point 2) (hy : ψ y ≠ 0) (hz : ψ z ≠ 0) (hyz : y ≠ z) := field_s_limit W hb (hx.trans hr)
    ((hψx.inside y hy).trans_lt hr) ((hψx.inside z hz).trans_lt hr) (hψx.ne hδ hy).symm (hψx.ne hδ hz).symm hyz hX
  generalize (limitField ν U v t).s b b = f at hm hd hl ⊢
  exact double_fatou hψx.continuous hψx.continuous (H := fun k => f (X k)) (fun k => hm (X k)) (hm x) hl
    (ENNReal.tendsto_ofReal hB) (h.mono fun k hk => (hd k).trans_le (ENNReal.ofReal_le_ofReal hk))

theorem arm_mass_nonneg (hb : Leg t b) (hψ : Around r δ x ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < t) :
    0 ≤ ∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![x,y] := integral_nonneg fun y => by
  by_cases hy : ψ y = 0
  · exact (by rw [hy,zero_mul] : ψ y*_ = 0).ge
  · exact mul_nonneg (hψ.nonneg y) ((good_arm W hb).nonneg W.joint (fun _ => hb.nonneg)
      (spots_two hx ((hψ.inside y hy).trans_lt hr) (hψ.ne hδ hy).symm))

theorem cross_mass_nonneg (ha : Leg t a) (hb : Leg t b) (hψ : Around r δ x ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < t) :
    0 ≤ ∫ y, ψ y*crossValue ν U v a b x y := integral_nonneg fun y => by
  by_cases hy : ψ y = 0
  · exact (by rw [hy,zero_mul] : ψ y*_ = 0).ge
  · exact mul_nonneg (hψ.nonneg y) (cross_nonneg W ha hb hx ((hψ.inside y hy).trans_lt hr) (hψ.ne hδ hy).symm)

/-- Sites close to x at which the inequality of one mark holds. -/
theorem site_sequence (ha : Leg t a) (hb : Leg t b) (hψ : ∀ X, ‖X-x‖ ≤ δ → Around r δ X ψ) (hr : r < t) (hδ : 0 < δ)
    (hx : ‖x‖ < r) : ∃ X : ℕ → Point 2, Tendsto X atTop (𝓝 x) ∧ ∀ k, ‖X k-x‖ ≤ δ ∧ ‖X k‖ ≤ r ∧
      0 ≤ bothMass ν U v ψ b (X k) ∧
      (gaze ν U v (fun _ : Unit => a) armLabel fun _ => X k)^2*(bothMass ν U v ψ b (X k)/16) -
        2*(gaze ν U v (fun _ : Unit => a) armLabel fun _ => X k) *
          ((∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![X k,y])/2)*((∫ y, ψ y*crossValue ν U v a b (X k) y)/4) +
        legsValue ν U v a a (X k)/2*((∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![X k,y])/2)^2 ≤ 0 := by
  let ρ : ℕ → ℝ := fun k => min δ (r-‖x‖)*(1/((k:ℝ)+1))
  have hm : 0 < min δ (r-‖x‖) := lt_min hδ (sub_pos.mpr hx)
  have hρ (k : ℕ) : 0 < ρ k := mul_pos hm Nat.one_div_pos_of_nat
  have hρ' (k : ℕ) : ρ k ≤ min δ (r-‖x‖) := mul_le_of_le_one_right hm.le
    ((div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k]))
  have hl : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min δ (r-‖x‖))
  have key (k : ℕ) : ∃ X : Point 2, ‖X-x‖ ≤ ρ k ∧ ‖X‖ ≤ r ∧ 0 ≤ bothMass ν U v ψ b X ∧
      (gaze ν U v (fun _ : Unit => a) armLabel fun _ => X)^2*(bothMass ν U v ψ b X/16) -
        2*(gaze ν U v (fun _ : Unit => a) armLabel fun _ => X) *
          ((∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2)*((∫ y, ψ y*crossValue ν U v a b X y)/4) +
        legsValue ν U v a a X/2*((∫ y, ψ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2)^2 ≤ 0 := by
    obtain ⟨π,hπ⟩ := exists_peak x (hρ k)
    have near (X : Point 2) (hX : ‖X-x‖ ≤ ρ k) : ‖X-x‖ ≤ δ ∧ ‖X‖ ≤ r := by
      have h₁ := hX.trans (hρ' k)
      refine ⟨h₁.trans (min_le_left ..),?_⟩
      linarith only [norm_le_norm_add_norm_sub' X x,h₁,min_le_right δ (r-‖x‖)]
    have hπx (X : Point 2) (hX : π X ≠ 0) : ‖X-x‖ ≤ ρ k := (hπ.near X hX).le
    have C : Cast t r δ π ![a,b] fun _ => ψ := by
      refine ⟨hr,hδ,hπ.continuous,hπ.nonneg,hπ.nonzero,fun X hX => (near X (hπx X hX)).2,fun p => ?_,
        fun _ X hX => hψ X (near X (hπx X hX)).1,?_⟩
      · fin_cases p; exacts [ha,hb]
      · obtain ⟨M,L,hB⟩ := (hψ x (by rw [sub_self,norm_zero]; exact hδ.le)).bump
        exact ⟨M,L,fun _ => hB⟩
    obtain ⟨X,N,hX,hN,hC,hM⟩ := argue W C
    have hXρ : ‖X-x‖ ≤ ρ k := closure_minimal (s := Function.support π) (t := {X | ‖X-x‖ ≤ ρ k}) hπx
      (isClosed_le (by fun_prop) continuous_const) hX
    obtain ⟨g₁,g₂⟩ := near X hXρ
    refine ⟨X,hXρ,g₂,?_,?_⟩
    · have h := hN.arms 1 1 0 0
      rw [hM.arms 1 0] at h
      change 0 ≤ bothMass ν U v ψ b X/16 at h
      linarith only [h]
    · have h := hC {0} {1} {0} 1 1 1 zero_le_one zero_le_one zero_le_one
      simp only [Finset.sum_singleton,Pi.one_apply,one_mul] at h
      rw [hM.leg,hM.arm,hM.pair,hM.cross,hM.arms] at h
      have e := (crossMass_eq W (hψ X g₁) ha hb hδ hr g₂).2
      rw [← e]
      exact h
  choose X h₁ h₂ h₃ h₄ using key
  refine ⟨X,?_,fun k => ⟨(h₁ k).trans ((hρ' k).trans (min_le_left ..)),h₂ k,h₃ k,h₄ k⟩⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) h₁ hl)

/-- The form of one mark when the first leg does not vanish. -/
theorem form_pos (ha : Leg t a) (hb : Leg t b) (h₀ : a ≠ 0) (hx : ‖x‖ < t) (hψ : Mark t x ψ) :
    double ψ ψ ((limitField ν U v t).s b b x) ≠ ⊤ ∧ (limitField ν U v t).A a x^2*(double ψ ψ ((limitField ν U v t).s b b x)).toReal -
        2*(limitField ν U v t).A a x*(mass ψ ((limitField ν U v t).w b x)).toReal*(mass ψ ((limitField ν U v t).n a b x)).toReal +
          (limitField ν U v t).J a a x*(mass ψ ((limitField ν U v t).w b x)).toReal^2 ≤ 0 := by
  obtain ⟨r,δ,hr,hδ,hxr,hA⟩ := hψ.around hx
  have hψx := hA x (by rw [sub_self,norm_zero]; exact hδ.le)
  obtain ⟨X,hX,hs⟩ := site_sequence W ha hb hA hr hδ hxr
  obtain ⟨m₁,m₂⟩ := arm_mass W hb hψx hr hδ hx
  obtain ⟨n₁,n₂⟩ := cross_mass W ha hb hψx hr hδ hx
  have ho : IsOpen {x : Point 2 | ‖x‖ < t} := isOpen_lt continuous_norm continuous_const
  have a₃ := ((continuous_leg W ha).continuousAt (ho.mem_nhds hx)).tendsto.comp hX
  have j₃ := (((continuous_legs W ha ha).continuousAt (ho.mem_nhds hx)).tendsto.comp hX).div_const 2
  rw [m₁,n₁,ENNReal.toReal_ofReal (div_nonneg (arm_mass_nonneg W hb hψx hr hδ hx) zero_le_two),
    ENNReal.toReal_ofReal (div_nonneg (cross_mass_nonneg W ha hb hψx hr hδ hx) (by norm_num)),field_A hx,field_J hx]
  exact pass a₃ ((m₂ X hX).div_const 2) ((n₂ X hX).div_const 4) j₃ (leg_pos W ha h₀ hx)
    (S := fun k => bothMass ν U v ψ b (X k)/16) (fun k => div_nonneg (hs k).2.2.1 (by norm_num)) (fun k => (hs k).2.2.2)
      fun B B₀ hB h => both_fatou W hb hA hr hδ hxr hX (fun k => ⟨(hs k).1,(hs k).2.1⟩) hB h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
