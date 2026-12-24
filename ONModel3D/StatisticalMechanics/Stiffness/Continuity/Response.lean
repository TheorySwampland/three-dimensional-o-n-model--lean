module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Sweep
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Upper

/-! The response coefficient is the lower limit of the diagonal twist symbol
on the plane transverse to the bond. A small turn along a face diagonal
carries this lower bound to an open box of momenta. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F F₁ : Momentum → ℂ} {ρ : ℝ}

/-- The low-momentum law of the twist symbol of one bond direction. -/
def HasPole (F : Momentum → ℂ) (i : Fin 3) (ρ : ℝ) : Prop :=
  Tendsto (fun k => (F k).re - ρ * (1 - k i ^ 2 / momentumSq k)) (𝓝[≠] 0) (𝓝 0)

theorem response_symbol (h : HasResponse β ν T T ρ) (i : Fin 3) :
    ∃ F : Momentum → ℂ, HasSymbol (twist β ν T T i i) 0 F ∧ HasPole F i ρ := by
  obtain ⟨F,hF,hl⟩ := h i i
  have h0 : ((Pi.single i 1 - Pi.single i 1 : Momentum) / 2) = 0 := by
    rw [sub_self]
    funext j
    simp
  rw [h0] at hF
  refine ⟨F,hF,?_⟩
  have hr := (Complex.continuous_re.tendsto 0).comp hl
  simpa [HasPole,Function.comp_def,pow_two] using hr

theorem pole_le (h : HasPole F 0 ρ) (hρ : 0 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : Momentum, k ≠ 0 → (∀ i, |k i| < r) → (F k).re ≤ ρ + ε := by
  have he := h.eventually_le_const hε
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at he
  obtain ⟨r,hr,hb⟩ := he
  refine ⟨r,hr,fun k hk hi => ?_⟩
  have h1 := hb (show dist k 0 < r by rw [dist_zero_right,pi_norm_lt_iff hr]; exact hi) hk
  have h2 : 0 ≤ k 0 ^ 2 / momentumSq k := div_nonneg (sq_nonneg _) (momentumSq_pos hk).le
  nlinarith

variable (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
  (hF : HasSymbol (twist β ν T T 0 0) 0 F)
include hr hT hF

/-- The twist symbol increases with both transverse momenta. -/
theorem twist_transverse {x q z q' z' : ℝ} (hx : |x| < Real.pi) (hq : 0 < q) (hqq : q ≤ q')
    (hq' : q' < Real.pi) (hz : 0 < z) (hzz : z ≤ z') (hz' : z' < Real.pi) :
    (F ![x,q,z]).re ≤ (F ![x,q',z']).re := by
  have ha {s s' : ℝ} (h : 0 < s) (h' : s ≤ s') : |s| ≤ |s'| := by
    rwa [abs_of_pos h,abs_of_pos (h.trans_le h')]
  have hm {s s' : ℝ} (h : 0 < s) (h' : s ≤ s') (h1 : s' < Real.pi) : |s| < Real.pi := by
    rw [abs_of_pos h]
    exact h'.trans_lt h1
  have hq0 := hq.trans_le hqq
  have hz0 := hz.trans_le hzz
  have h1 := (twist_axis hr hT hF (j := 1) (l := 2) (by decide) (by decide) (by decide)
    (k := ![x,q,z]) (k' := ![x,q',z]) (mem_interior hx (hm hq hqq hq') (hm hz hzz hz'))
    (ne_zero_of_coord 2 hz.ne') (mem_interior hx (hm hq0 le_rfl hq') (hm hz hzz hz'))
    (ne_zero_of_coord 2 hz.ne') rfl rfl (ha hq hqq)).2
  have h2 := (twist_axis hr hT hF (j := 2) (l := 1) (by decide) (by decide) (by decide)
    (k := ![x,q',z]) (k' := ![x,q',z']) (mem_interior hx (hm hq0 le_rfl hq') (hm hz hzz hz'))
    (ne_zero_of_coord 2 hz.ne') (mem_interior hx (hm hq0 le_rfl hq') (hm hz0 le_rfl hz'))
    (ne_zero_of_coord 2 hz0.ne') rfl rfl (ha hz hzz)).2
  exact h1.trans h2

theorem response_le (h : HasPole F 0 ρ) {q z : ℝ} (hq : 0 < q) (hq' : q < Real.pi) (hz : 0 < z)
    (hz' : z < Real.pi) : ρ ≤ (F ![0,q,z]).re := by
  have hc : Continuous fun s : ℝ => (![0,s * q,s * z] : Momentum) :=
    continuous_vector continuous_const (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const)
  have hp : Tendsto (fun s : ℝ => (![0,s * q,s * z] : Momentum)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht := hc.tendsto 0
      have h0 : (![0,0 * q,0 * z] : Momentum) = 0 := by
        rw [zero_mul,zero_mul]
        exact funext (forall_three rfl rfl rfl)
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ne_zero_of_coord 1 (mul_pos hs hq).ne'
  have hl := h.comp hp
  have hv : Tendsto (fun s : ℝ => (F ![0,s * q,s * z]).re) (𝓝[>] 0) (𝓝 ρ) := by
    have ha := hl.add_const ρ
    rw [zero_add] at ha
    refine ha.congr fun s => ?_
    change (F ![0,s * q,s * z]).re - ρ * (1 - (0:ℝ) ^ 2 / _) + ρ = _
    rw [zero_pow two_ne_zero,zero_div]
    ring
  refine le_of_tendsto hv ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s ⟨hs,hs1⟩
  exact twist_transverse hr hT hF (by simp [Real.pi_pos]) (mul_pos hs hq)
    (mul_le_of_le_one_left hq.le hs1.le) hq' (mul_pos hs hz)
    (mul_le_of_le_one_left hz.le hs1.le) hz'

/-- The response is at most the symbol on a box, up to the rate of the turn. -/
theorem response_box (h : HasPole F 0 ρ) (hF₁ : HasSymbol (twist β ν T T 1 1) 0 F₁) {t η : ℝ}
    (ht : 0 < t) (ht1 : 4 * t ≤ 1) (hη : η ≤ t / 4) {k : Momentum}
    (hk : k ∈ openBox ![0,3 * t,2 * t] ![η,4 * t,3 * t]) :
    ρ ≤ (F k).re + 24 * η / Real.sin (t / 2) ^ 2 *
      load β ν T (openBox ![0,t,t] ![t,2 * t,2 * t]) := by
  have h2 := Real.two_le_pi
  obtain ⟨q,hq,hrate⟩ := current_rate hr hT hF hF₁ (isOpen_openBox ![0,t,t] ![t,2 * t,2 * t])
    (openBox_nonempty (forall_three (show 0 < t from ht) (show t < 2 * t by linarith)
      (show t < 2 * t by linarith))) (τ := t) (fun q hq => by
        have h0 : 0 < q 0 ∧ q 0 < t := hq 0
        have h1 : t < q 1 ∧ q 1 < 2 * t := hq 1
        have h2 : t < q 2 ∧ q 2 < 2 * t := hq 2
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
  have q0 : 0 < q 0 ∧ q 0 < t := hq 0
  have q1 : t < q 1 ∧ q 1 < 2 * t := hq 1
  have q2 : t < q 2 ∧ q 2 < 2 * t := hq 2
  have k0 : 0 < k 0 ∧ k 0 < η := hk 0
  have k1 : 3 * t < k 1 ∧ k 1 < 4 * t := hk 1
  have k2 : 2 * t < k 2 ∧ k 2 < 3 * t := hk 2
  have hlow := response_le hr hT hF h (q := q 0 + q 1) (z := q 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hpath := le_of_path hF (f := fun d => turned (q 0 + q 1) (q 2) d)
    (B := (F (turned (q 0 + q 1) (q 2) (k 0))).re + 24 * η / Real.sin (t / 2) ^ 2 *
      load β ν T (openBox ![0,t,t] ![t,2 * t,2 * t]))
    (continuous_vector continuous_id (continuous_const.sub continuous_id) continuous_const)
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 (by
        change q 2 ≠ 0
        linarith)) (by
      filter_upwards [Ioo_mem_nhdsGT (k0.1.trans k0.2)] with d hd
      linarith [hrate hη hd.1 hd.2.le k0.1 k0.2.le])
  have h0 : turned (q 0 + q 1) (q 2) 0 = ![0,q 0 + q 1,q 2] := by rw [turned,sub_zero]
  rw [h0] at hpath
  have hup := twist_transverse hr hT hF (x := k 0) (q := q 0 + q 1 - k 0) (q' := k 1)
    (z := q 2) (z' := k 2) (abs_lt.mpr ⟨by linarith,by linarith⟩) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hk' : (![k 0,k 1,k 2] : Momentum) = k := funext (forall_three rfl rfl rfl)
  rw [hk'] at hup
  change (F (turned (q 0 + q 1) (q 2) (k 0))).re ≤ _ at hup
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
