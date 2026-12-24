module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodWide

/-! Two legs from arbitrary windows to one double at a moving site. The windows are shifted to the origin, and close windows have close readings. The convergence is uniform on every ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index Lift)
open scoped Topology
variable {κ l ι : Type} [Fintype κ] [Fintype l] {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η α δ ε M R : ℝ} {n L : ℕ} {a b : Point 2 → ℝ} {p p' r : κ → Point 2 → ℝ} {q : κ ⊕ l → Label}


/-- Words with close products of windows are close. -/
theorem smear_close [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, Bump (p k) M L) (hp' : ∀ k, Bump (p' k) M L)
    (hr : ∀ k, Bump (r k) M L) (h : ∀ Y : κ → Point 2, |(∏ k, p k (Y k))-∏ k, p' k (Y k)| ≤ δ*∏ k, r k (Y k))
    (z : l → Site) : |smear ν n p q z-smear ν n p' q z| ≤ δ*smear ν n r q z := by
  rw [smear_sum hp,smear_sum hp',smear_sum hr,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity),
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hk := kernel_nonneg hν (2^n) q (Sum.elim x z)
  rw [integrand,integrand,integrand,← sub_mul,abs_mul,abs_of_nonneg hk,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) hk

/-- A plateau of height one on the ball of radius L. -/
def cap (L : ℕ) (Y : Point 2) : ℝ := max 0 (min 1 (L+1-‖Y‖))

theorem cap_continuous (L : ℕ) : Continuous (cap L) := by unfold cap; fun_prop

theorem cap_one {Y : Point 2} (h : ‖Y‖ ≤ L) : cap L Y = 1 := by
  rw [cap,min_eq_left (by linarith only [h]),max_eq_right zero_le_one]

theorem cap_bump (L : ℕ) : Bump (cap L) 1 (L+1) where
  nonneg _ := le_max_left _ _
  upper _ := max_le zero_le_one (min_le_left _ _)
  support Y hY := by
    by_contra hn
    push_cast at hn
    exact hY (max_eq_left ((min_le_right _ _).trans (by linarith only [not_le.mp hn])))

/-- Two windows shifted by a converging sequence. -/
theorem shift_close (ha : Continuous a) (hA : Bump a M L) {P : ι → Point 2} {X : Point 2} (hP : Tendsto P U (𝓝 X)) (hε : 0 < ε) :
    ∀ᶠ i in U, ∀ Y, |a (Y+P i)-a (Y+X)| ≤ ε := by
  have hc : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall (0:Point 2) L) fun Y hY => by
    by_contra h
    exact hY (mem_closedBall_zero_iff.mpr (hA.support Y h))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous ha) ε hε
  filter_upwards [Metric.tendsto_nhds.mp hP δ hδ] with i hi Y
  have := h (show dist (Y+P i) (Y+X) < δ by rwa [dist_add_left])
  rw [Real.dist_eq] at this
  exact this.le

theorem shift_bump (hA : Bump a M L) {P : Point 2} {K : ℕ} (hP : ‖P‖ ≤ K) : Bump (fun Y => a (Y+P)) M (L+K) :=
  ⟨fun Y => hA.nonneg (Y+P),fun Y => hA.upper _,fun Y hY => by
    have h₁ := hA.support _ hY
    have h₂ := norm_sub_le (Y+P) P
    rw [add_sub_cancel_right] at h₂
    push_cast
    linarith only [h₁,h₂,hP]⟩

/-- A word at a site as a word at the origin. -/
theorem smear_origin (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (p : κ → Point 2 → ℝ) (q : κ ⊕ Unit → Label) (x : Site) :
    smear ν n p q (fun _ => x) = smear ν n (fun k Y => p k (Y+point n x)) q fun _ => 0 := by
  have h := smear_shift hν n (fun k Y => p k (Y+point n x)) q (fun _ : Unit => 0) x
  simpa only [sub_add_cancel,add_zero] using h

/-- Products of close windows below a common multiple of the plateau. -/
theorem product_close {s t s' t' M ε : ℝ} (hs : 0 ≤ s) (ht' : 0 ≤ t') (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h₁ : |s-s'| ≤ ε) (h₂ : |t-t'| ≤ ε) (h₃ : s ≤ M) (h₄ : t' ≤ M) : |s*t-s'*t'| ≤ 2*M*ε := by
  have e : s*t-s'*t' = s*(t-t')+(s-s')*t' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht']
  have := mul_le_mul h₃ h₂ (abs_nonneg _) hM
  have := mul_le_mul h₁ h₄ ht' hε
  linarith only [‹s*|t-t'| ≤ M*ε›,this]

/-- A word at converging sites from the limit of the shifted word at the origin. -/
theorem site_limit [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, Bump (p k) M L) (q : κ ⊕ Unit → Label)
    {x : ι → Site} {X : Point 2} (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) {c K : ℝ} {J : ℕ} (hJ : ‖X‖+1 ≤ J)
    (h₀ : Tendsto (fun i => smear ν (v i) (fun k Y => p k (Y+X)) q fun _ => 0) U (𝓝 c))
    (hK : ∀ᶠ i in U, smear ν (v i) (fun _ : κ => cap (L+J)) q (fun _ => 0) ≤ K)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ Y : κ → Point 2, |(∏ k, p k (Y k+point (v i) (x i)))-∏ k, p k (Y k+X)| ≤
      ε*∏ k, cap (L+J) (Y k)) :
    Tendsto (fun i => smear ν (v i) p q fun _ => x i) U (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/(2*(|K|+1))
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.tendsto_nhds.mp h₀ (ε/2) (half_pos hε),hK,hc δ hδ,Metric.tendsto_nhds.mp hx 1 one_pos] with i h₁ h₂ h₃ h₄
  have hP : ‖point (v i) (x i)‖ ≤ J := by
    rw [dist_eq_norm] at h₄
    have := norm_sub_norm_le (point (v i) (x i)) X
    linarith only [this,h₄,hJ]
  let M' := max M 1
  have b₁ (k : κ) : Bump (fun Y => p k (Y+point (v i) (x i))) M' (L+J+1) :=
    (shift_bump (hp k) hP).enlarge (le_max_left _ _) (Nat.le_succ _)
  have b₂ (k : κ) : Bump (fun Y => p k (Y+X)) M' (L+J+1) :=
    (shift_bump (hp k) (by linarith only [hJ])).enlarge (le_max_left _ _) (Nat.le_succ _)
  have h := smear_close (n := v i) (q := q) hν b₁ b₂ (fun _ => (cap_bump (L+J)).enlarge (le_max_right _ _) le_rfl) h₃ fun _ => 0
  rw [smear_origin hν]
  have h₅ := h.trans (mul_le_mul_of_nonneg_left (h₂.trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))) hδ.le)
  have h₆ : δ*(|K|+1) = ε/2 := by simp only [δ]; field_simp
  rw [h₆] at h₅
  have h₇ := dist_triangle (smear ν (v i) (fun k Y => p k (Y+point (v i) (x i))) q fun _ => 0)
    (smear ν (v i) (fun k Y => p k (Y+X)) q fun _ => 0) c
  rw [Real.dist_eq (smear ν (v i) (fun k Y => p k (Y+point (v i) (x i))) q fun _ => 0)
    (smear ν (v i) (fun k Y => p k (Y+X)) q fun _ => 0)] at h₇
  linarith only [h₇,h₁,h₅]

/-- A limit along all moving sites is continuous. -/
theorem moving_point {Φ : Point 2 → ℝ} {s : ι → Site → ℝ} (hv : Tendsto v U atTop)
    (h : ∀ (x : ι → Site) (X : Point 2), Tendsto (fun i => point (v i) (x i)) U (𝓝 X) → Tendsto (fun i => s i (x i)) U (𝓝 (Φ X))) :
    Continuous Φ := by
  have h₁ := moving_continuous (l := Unit) (Φ := fun Z => Φ (Z ())) (s := fun i z => s i (z ())) hv isOpen_univ
    fun Z _ z hz => h _ _ (hz ())
  have h₂ := (continuousOn_univ.mp h₁).comp (continuous_pi fun _ : Unit => continuous_id)
  exact h₂

/-- Convergence along all moving sites is uniform on every ball. -/
theorem moving_uniform {Φ : Point 2 → ℝ} {s : ι → Site → ℝ} (hv : Tendsto v U atTop)
    (h : ∀ (x : ι → Site) (X : Point 2), Tendsto (fun i => point (v i) (x i)) U (𝓝 X) → Tendsto (fun i => s i (x i)) U (𝓝 (Φ X)))
    (R : ℝ) (hε : 0 < ε) : ∀ᶠ i in U, ∀ x : Site, ‖point (v i) x‖ ≤ R → |s i x-Φ (point (v i) x)| ≤ ε := by
  have hΦ := moving_point hv h
  by_contra hn
  rw [Ultrafilter.eventually_not.symm] at hn
  classical
  let P (i : ι) (x : Site) : Prop := ‖point (v i) x‖ ≤ R ∧ ε < |s i x-Φ (point (v i) x)|
  let x (i : ι) : Site := if h : ∃ x, P i x then h.choose else 0
  have hP : ∀ᶠ i in U, P i (x i) := hn.mono fun i hi => by
    push Not at hi
    have he : ∃ x, P i x := hi
    simp only [x,dite_eq_left he]
    exact he.choose_spec
  obtain ⟨X,-,hX⟩ := (isCompact_closedBall (0:Point 2) R).ultrafilter_le_nhds (U.map fun i => point (v i) (x i)) (by
    rw [le_principal_iff]
    exact hP.mono fun i hi => mem_closedBall_zero_iff.mpr hi.1)
  have hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X) := hX
  have h₁ := (h x X hx).sub ((hΦ.tendsto X).comp hx)
  rw [sub_self] at h₁
  obtain ⟨i,hi,hi'⟩ := (hP.and (Metric.tendsto_nhds.mp h₁ ε hε)).exists
  rw [Real.dist_eq,sub_zero] at hi'
  exact lt_irrefl _ (hi.2.trans hi')

/-- One leg window seen from a point, in the scaling limit. -/
def magnet (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a : Point 2 → ℝ) (X : Point 2) : ℝ :=
  ∫ Y, a Y*profile ν (U:Filter ι) v .magnetic (Y-X)

theorem magnet_shift (a : Point 2 → ℝ) (X : Point 2) : magnet ν U v (fun Y => a (Y+X)) 0 = magnet ν U v a X := by
  rw [magnet,magnet,← integral_add_right_eq_self (fun Y => a Y*profile ν (U:Filter ι) v .magnetic (Y-X)) X]
  simp only [sub_zero,add_sub_cancel_right]

theorem index_zero (n : ℕ) : index n (0:Point 2) = 0 := by
  have h : point n (0:Site) = 0 := by
    have := Harmonic.Volume.snap_norm n (0:Site)
    rw [norm_zero,zero_div] at this
    exact norm_eq_zero.mp this
  rw [← h,index_point]

variable (W : World ν η U v)
include W

theorem origin_leg (ha : Continuous a) (hA : Bump a M L) :
    Tendsto (fun i => smear ν (v i) (fun _ : Unit => a) armLabel fun _ => 0) U (𝓝 (magnet ν U v a 0)) := by
  have h := arm_limit W.joint W.pos.le ha hA 0
  refine h.congr fun i => ?_
  rw [index_zero,arm_smear W.joint.free]

/-- One leg at converging sites. -/
theorem site_leg (ha : Continuous a) (hA : Bump a M L) {x : ι → Site} {X : Point 2}
    (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) (fun _ : Unit => a) armLabel fun _ => x i) U (𝓝 (magnet ν U v a X)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (‖X‖+1)
  have h₀ := origin_leg W (ha.comp (continuous_id.add continuous_const)) (shift_bump hA (P := X) (K := J) (by linarith only [hJ]))
  have h₁ := origin_leg W (cap_continuous (L+J)) (cap_bump (L+J))
  refine site_limit W.joint.free (fun _ => hA) armLabel hx hJ (K := magnet ν U v (cap (L+J)) 0+1) ?_ ?_ fun ε hε => ?_
  · rw [← magnet_shift]; exact h₀
  · exact (h₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi => hi.le
  · filter_upwards [shift_close ha hA hx hε,Metric.tendsto_nhds.mp hx 1 one_pos] with i hi h₄ Y
    rw [Fintype.prod_unique,Fintype.prod_unique,Fintype.prod_unique]
    by_cases hY : ‖Y default‖ ≤ (L+J:ℕ)
    · rw [cap_one hY,mul_one]; exact hi _
    · have z₁ : a (Y default+point (v i) (x i)) = 0 := by
        by_contra h
        have k₁ := (shift_bump hA (P := point (v i) (x i)) (K := J) (by
          rw [dist_eq_norm] at h₄
          have := norm_sub_norm_le (point (v i) (x i)) X
          linarith only [this,h₄,hJ])).support (Y default) h
        exact hY k₁
      have z₂ : a (Y default+X) = 0 := by
        by_contra h
        exact hY ((shift_bump hA (P := X) (K := J) (by linarith only [hJ])).support (Y default) h)
      rw [z₁,z₂,sub_zero,abs_zero]
      exact mul_nonneg hε.le ((cap_bump (L+J)).nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
