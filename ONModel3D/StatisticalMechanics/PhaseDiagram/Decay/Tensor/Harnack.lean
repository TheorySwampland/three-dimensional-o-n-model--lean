module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.ConvexKernel
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Comparison of sets through Laplacians of test functions vanishing near the
origin. A compact set avoiding the origin is below every ball around every
other point. This is the Harnack inequality in dual form, without constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter Set Metric
open scoped Topology
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space axis laplacian divField)

/-- A compactly supported function of class two vanishing near the origin. -/
structure IsTest (φ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  compact : HasCompactSupport φ
  away : φ =ᶠ[𝓝 0] fun _ => 0

variable {φ ψ : Space → ℝ} {K P Q : Set Space}

theorem isTest_zero : IsTest fun _ => 0 :=
  ⟨contDiff_const,HasCompactSupport.zero,Eventually.of_forall fun _ => rfl⟩

theorem IsTest.add_mul (hφ : IsTest φ) (hψ : IsTest ψ) (c : ℝ) :
    IsTest fun x => φ x + c * ψ x := by
  refine ⟨hφ.smooth.add (contDiff_const.mul hψ.smooth),hφ.compact.add hψ.compact.mul_left,?_⟩
  filter_upwards [hφ.away,hψ.away] with x h1 h2
  rw [h1,h2,mul_zero,add_zero]

theorem IsTest.rescale (hφ : IsTest φ) {t : ℝ} (ht : t ≠ 0) : IsTest fun x => φ (t • x) := by
  refine ⟨hφ.smooth.comp (contDiff_const_smul t),hφ.compact.comp_smul ht,?_⟩
  have h : Tendsto (fun x : Space => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul t).tendsto (0 : Space)
  exact h.eventually hφ.away

theorem slope_add_mul {u v : Space → ℝ} {x : Space} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (c : ℝ) (i : Fin 3) :
    Newton.slope (fun z => u z + c * v z) i x = Newton.slope u i x + c * Newton.slope v i x := by
  have h : HasFDerivAt (fun z => u z + c * v z) (fderiv ℝ u x + c • fderiv ℝ v x) x :=
    hu.hasFDerivAt.add (hv.hasFDerivAt.const_mul c)
  rw [Newton.slope,h.fderiv]
  simp [Newton.slope]

theorem laplacian_add_mul (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (c : ℝ) (x : Space) :
    laplacian (fun z => φ z + c * ψ z) x = laplacian φ x + c * laplacian ψ x := by
  have h (i : Fin 3) : Newton.slope (fun z => φ z + c * ψ z) i =
      fun z => Newton.slope φ i z + c * Newton.slope ψ i z := funext fun z =>
    slope_add_mul (hφ.differentiable (by norm_num) z) (hψ.differentiable (by norm_num) z) c i
  simp only [laplacian,divField,h,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => slope_add_mul
    ((Newton.contDiff_slope hφ i).differentiable (by norm_num) x)
    ((Newton.contDiff_slope hψ i).differentiable (by norm_num) x) c i

theorem slope_rescale (u : Space → ℝ) (t : ℝ) (i : Fin 3) (x : Space) :
    Newton.slope (fun z => u (t • z)) i x = t * Newton.slope u i (t • x) := by
  rw [Newton.slope,fderiv_comp_smul]
  rfl

theorem laplacian_rescale (hφ : ContDiff ℝ 2 φ) (t : ℝ) (x : Space) :
    laplacian (fun z => φ (t • z)) x = t^2 * laplacian φ (t • x) := by
  simp only [laplacian,divField,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Newton.slope (fun z => φ (t • z)) i =
      fun z => (fun _ => (0 : ℝ)) z + t * (fun w => Newton.slope φ i (t • w)) z :=
    funext fun z => by rw [slope_rescale,zero_add]
  have hd : DifferentiableAt ℝ (fun w => Newton.slope φ i (t • w)) x :=
    (((Newton.contDiff_slope hφ i).comp (contDiff_const_smul t)).differentiable (by norm_num)) x
  rw [h,slope_add_mul (differentiableAt_const _) hd,slope_rescale (Newton.slope φ i)]
  simp [Newton.slope]
  ring

/-- The indicator with real values. -/
def mark (K : Set Space) : Space → ℝ := K.indicator fun _ => 1

theorem mark_nonneg (K : Set Space) (x : Space) : 0 ≤ mark K x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem mark_mono (h : K ⊆ P) (x : Space) : mark K x ≤ mark P x :=
  indicator_le_indicator_of_subset h (fun _ => zero_le_one) x

/-- The indicator of `K` is at most a Laplacian plus a multiple of that of `P`. -/
def Below (K P : Set Space) : Prop :=
  ∃ φ, IsTest φ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, mark K x ≤ laplacian φ x + C * mark P x

theorem laplacian_zero (x : Space) : laplacian (fun _ => 0) x = 0 := by
  have h (i : Fin 3) : Newton.slope (fun _ : Space => (0 : ℝ)) i = fun _ => 0 := by
    funext z
    simp [Newton.slope]
  simp [laplacian,divField,h]

theorem below_of_subset (h : K ⊆ P) : Below K P :=
  ⟨_,isTest_zero,1,zero_le_one,fun x => by
    rw [laplacian_zero,zero_add,one_mul]
    exact mark_mono h x⟩

theorem Below.trans (h : Below K P) (g : Below P Q) : Below K Q := by
  obtain ⟨φ,hφ,C,hC,h⟩ := h
  obtain ⟨ψ,hψ,D,hD,g⟩ := g
  refine ⟨_,hφ.add_mul hψ C,C*D,mul_nonneg hC hD,fun x => ?_⟩
  rw [laplacian_add_mul hφ.smooth hψ.smooth]
  linarith [h x,mul_le_mul_of_nonneg_left (g x) hC]

theorem Below.union (h : Below K Q) (g : Below P Q) : Below (K ∪ P) Q := by
  obtain ⟨φ,hφ,C,hC,h⟩ := h
  obtain ⟨ψ,hψ,D,hD,g⟩ := g
  refine ⟨_,hφ.add_mul hψ 1,C+D,add_nonneg hC hD,fun x => ?_⟩
  rw [laplacian_add_mul hφ.smooth hψ.smooth]
  have h1 : mark (K ∪ P) x ≤ mark K x + mark P x := by
    by_cases hK : x ∈ K <;> by_cases hP : x ∈ P <;> simp [mark,hK,hP]
  linarith [h x,g x]

/-- Division by a positive constant. -/
theorem exists_test_of_mul {c : ℝ} (hc : 0 < c) (hφ : IsTest φ) {f g : Space → ℝ}
    (h : ∀ x, c * f x ≤ laplacian φ x + g x) :
    ∃ ψ, IsTest ψ ∧ ∀ x, f x ≤ laplacian ψ x + c⁻¹ * g x := by
  refine ⟨_,isTest_zero.add_mul hφ c⁻¹,fun x => ?_⟩
  rw [laplacian_add_mul contDiff_const hφ.smooth,laplacian_zero,zero_add,← mul_add]
  exact (le_inv_mul_iff₀ hc).mpr (h x)

/-- The profile for a ball: convex below `δ⁻¹`, zero above twice that. -/
def bump (s₁ δ s : ℝ) : ℝ := cube (s-s₁) * (1 - Real.smoothTransition (δ*s-1))

theorem isProfile_bump {s₁ δ : ℝ} (h1 : 0 < s₁) (hδ : 0 < δ) :
    IsProfile (bump s₁ δ) s₁ (2/δ) := by
  refine ⟨?_,h1,by positivity,fun s hs => ?_,fun s hs => ?_⟩
  · exact (contDiff_cube.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub ((Real.smoothTransition.contDiff (n := 2)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  · rw [bump,cube,max_eq_right (sub_nonpos.mpr hs)]
    ring
  · rw [div_le_iff₀ hδ] at hs
    rw [bump,Real.smoothTransition.one_of_one_le (by linarith)]
    ring

theorem deriv_deriv_bump {s₁ δ s : ℝ} (hδ : 0 < δ) (hs : s < δ⁻¹) :
    deriv (deriv (bump s₁ δ)) s = 6 * max (s-s₁) 0 := by
  have h1 : bump s₁ δ =ᶠ[𝓝 s] fun t => cube (t-s₁) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    have h2 : δ*t < 1 := by
      have := mul_lt_mul_of_pos_left (mem_Iio.mp ht) hδ
      rwa [mul_inv_cancel₀ hδ.ne'] at this
    rw [bump,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero,mul_one]
  have h2 : deriv (fun t => cube (t-s₁)) = fun t => 3 * (max (t-s₁) 0)^2 :=
    funext fun t => ((hasDerivAt_cube (t-s₁)).comp_sub_const t s₁).deriv
  rw [h1.deriv.deriv_eq,h2]
  exact ((hasDerivAt_cube_deriv (s-s₁)).comp_sub_const s s₁).deriv

theorem below_ball {y : Space} (hy : y ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Below (closedBall y (‖y‖/2)) (closedBall y δ) := by
  have h0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hp := isProfile_bump (s₁ := 3/(2*‖y‖)) (by positivity) hδ
  have ht : IsTest (radial y (bump (3/(2*‖y‖)) δ)) := by
    refine ⟨hp.contDiff_radial y,hp.compact_radial y,?_⟩
    filter_upwards [ball_mem_nhds (0 : Space) (show 0 < ‖y‖/3 by positivity)] with x hx
    rw [mem_ball_zero_iff] at hx
    refine hp.radial_eq_zero ?_
    rw [inv_div]
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨B,hB⟩ := (Newton.continuous_laplacian ht.smooth).bounded_above_of_compact_support
    (Newton.compact_laplacian ht.compact)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨c,hcd⟩ : ∃ c, c = 6 * (1/(2*‖y‖)) * (2/‖y‖)^4 := ⟨_,rfl⟩
  have hc : 0 < c := by rw [hcd]; positivity
  suffices hm : ∀ x, c * mark (closedBall y (‖y‖/2)) x ≤
      laplacian (radial y (bump (3/(2*‖y‖)) δ)) x + (c+B) * mark (closedBall y δ) x by
    obtain ⟨ψ,hψ,h⟩ := exists_test_of_mul hc ht hm
    exact ⟨ψ,hψ,c⁻¹*(c+B),by positivity,fun x => by rw [mul_assoc]; exact h x⟩
  intro x
  by_cases hx : x ∈ closedBall y δ
  · have h1 : mark (closedBall y δ) x = 1 := by simp [mark,hx]
    have h2 : mark (closedBall y (‖y‖/2)) x ≤ 1 := by
      simpa [mark] using mark_mono (subset_univ (closedBall y (‖y‖/2))) x
    have h3 := (abs_le.mp (hB x)).1
    rw [h1]
    nlinarith
  · have hxd := hx
    rw [mem_closedBall,dist_eq_norm,not_le] at hxd
    have h1 : 0 < ‖x-y‖ := hδ.trans hxd
    have h2 : mark (closedBall y δ) x = 0 := by simp only [mark,indicator_of_notMem hx]
    rw [h2,mul_zero,add_zero,hp.laplacian_radial,
      deriv_deriv_bump hδ ((inv_lt_inv₀ h1 hδ).mpr hxd)]
    by_cases hK : x ∈ closedBall y (‖y‖/2)
    · have h3 : mark (closedBall y (‖y‖/2)) x = 1 := by simp only [mark,indicator_of_mem hK]
      rw [mem_closedBall,dist_eq_norm] at hK
      have h4 : 2/‖y‖ ≤ ‖x-y‖⁻¹ := by
        rw [← inv_div]
        exact (inv_le_inv₀ (by positivity) h1).mpr hK
      have h5 : 1/(2*‖y‖) ≤ max (‖x-y‖⁻¹-3/(2*‖y‖)) 0 := by
        refine le_max_of_le_left ?_
        have : 2/‖y‖ - 3/(2*‖y‖) = 1/(2*‖y‖) := by field_simp; norm_num
        linarith
      rw [h3,mul_one,hcd]
      gcongr
    · have h3 : mark (closedBall y (‖y‖/2)) x = 0 := by simp only [mark,indicator_of_notMem hK]
      rw [h3,mul_zero]
      positivity

theorem exists_below_ball {p : Space} (hp : p ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {y : Space} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Below (closedBall y r) (closedBall p ρ) := by
  have hr : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have hs := (isConnected_compl_singleton_of_one_lt_rank hr (0 : Space)).isPreconnected
  refine hs.subset_of_closure_inter_subset
    (u := {y | ∃ r : ℝ, 0 < r ∧ Below (closedBall y r) (closedBall p ρ)}) ?_
    ⟨p,hp,ρ,hρ,below_of_subset subset_rfl⟩ ?_ hy
  · rw [Metric.isOpen_iff]
    rintro y ⟨r,hr,h⟩
    refine ⟨r/2,by positivity,fun z hz => ⟨r/2,by positivity,(below_of_subset ?_).trans h⟩⟩
    exact closedBall_subset_closedBall' (by linarith [mem_ball.mp hz])
  · rintro y ⟨hc,h0⟩
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr h0
    obtain ⟨z,⟨r,hr,h⟩,hz⟩ := Metric.mem_closure_iff.mp hc (‖y‖/8) (by positivity)
    have h1 : ‖y‖ - ‖z‖ ≤ dist y z := by rw [dist_eq_norm]; exact norm_sub_norm_le y z
    have h2 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨‖y‖/4,by positivity,(below_of_subset ?_).trans ((below_ball h2 hr).trans h)⟩
    exact closedBall_subset_closedBall' (by linarith)

/-- A compact set avoiding the origin is below every ball around another point. -/
theorem below_of_isCompact (hK : IsCompact K) (h0 : (0 : Space) ∉ K) {p : Space} (hp : p ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) : Below K (closedBall p ρ) := by
  refine hK.induction_on (p := fun S => Below S (closedBall p ρ)) (below_of_subset (empty_subset _))
    (fun s t h g => (below_of_subset h).trans g) (fun s t h g => h.union g) fun y hy => ?_
  obtain ⟨r,hr,h⟩ := exists_below_ball hp hρ (y := y) (fun h => h0 (h ▸ hy))
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hr),h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
