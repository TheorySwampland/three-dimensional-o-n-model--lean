module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TimedCell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Side

/-! Three marks of which the middle one lies in a site window. The mass of the outer marks, integrated against the site window, is finite for overlapping outer windows, and it bounds the sums over all paths in all large boxes. -/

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

/-- Two arms with the base at y, integrated over one mark in the window π. -/
def slab (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (t : ℝ) (b π : Point 2 → ℝ) (y z : Point 2) : ℝ :=
  ∫ X, π X*(limitField ν U v t).s b b y X z

theorem Far.weaken_left (h : Far δ π ψ) (hs : ∀ X, φ X ≠ 0 → ψ X ≠ 0) : Far δ π φ := fun X Y hX hY => h X Y hX (hs Y hY)

/-- A lattice form with bounded values gives a bound for the mass of two marks, tested on parts of one window. -/
theorem double_bound_on {H : Point 2 → Point 2 → ℝ} (hv : Tendsto v U atTop) (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2)
    (K : ∀ (Λ : Finset Site) (_ : ℕ), ↥Λ → ↥Λ → ℝ) (hK : ∀ Λ n x y, 0 ≤ K Λ n x y) {I : (Point 2 → ℝ) → (Point 2 → ℝ) → ℝ}
    (hψ : Spread r ψ) (hI : ∀ φ χ δ, Spread r φ → Spread r χ → (∀ X, φ X ≠ 0 → ψ X ≠ 0) → (∀ X, χ X ≠ 0 → ψ X ≠ 0) →
      Far δ φ χ → 0 < δ → double φ χ H = ENNReal.ofReal (I φ χ) ∧ 0 ≤ I φ χ ∧
        ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
          Tendsto (fun i => kernelSum (Λ i) (v i) (K (Λ i) (v i)) φ χ) U (𝓝 (I φ χ))) {L : ℕ} (hL : r ≤ L) :
    (∀ C : ℝ, (∀ᶠ i in U, ∀ᶠ Λ in atTop, kernelSum Λ (v i) (K Λ (v i)) ψ ψ ≤ C) → double ψ ψ H ≤ ENNReal.ofReal C) ∧
      ∀ j : ℕ, ∃ (S : ℝ) (Λ₀ : ι → Finset Site), 0 ≤ S ∧ ENNReal.ofReal S ≤ double ψ ψ H ∧ ∀ Λ : ι → Finset Site,
        (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Tendsto (fun i => ∑ p ∈ pairs L j, kernelSum (Λ i) (v i) (K (Λ i) (v i))
          (cut j ψ p.1) (cut j ψ p.2)) U (𝓝 S) := by
  have key (j : ℕ) : ∃ (S : ℝ) (Λ₀ : ι → Finset Site), 0 ≤ S ∧ ENNReal.ofReal S = ∑ p ∈ pairs L j, double (cut j ψ p.1) (cut j ψ p.2) H ∧
      ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Tendsto (fun i => ∑ p ∈ pairs L j, kernelSum (Λ i) (v i) (K (Λ i) (v i))
        (cut j ψ p.1) (cut j ψ p.2)) U (𝓝 S) := by
    have hp (p : {p : Site × Site // p ∈ pairs L j}) := hI (cut j ψ p.1.1) (cut j ψ p.1.2) (1/2^j) (cut_spread hψ j _)
      (cut_spread hψ j _) (fun X hX => left_ne_zero_of_mul hX) (fun X hX => left_ne_zero_of_mul hX)
        (cut_far (Finset.mem_filter.mp p.2).2) (by positivity)
    choose h₁ h₂ Λ₀ h₃ using hp
    obtain ⟨Ω,hΩ⟩ := common_boxes (U := U) hv Λ₀
    refine ⟨∑ p : {p : Site × Site // p ∈ pairs L j}, I (cut j ψ p.1.1) (cut j ψ p.1.2),Ω,Finset.sum_nonneg fun p _ => h₂ p,?_,fun Λ hΛ => ?_⟩
    · rw [ENNReal.ofReal_sum_of_nonneg fun p _ => h₂ p,← Finset.sum_coe_sort (pairs L j) fun p => double (cut j ψ p.1) (cut j ψ p.2) H]
      exact Finset.sum_congr rfl fun p _ => (h₁ p).symm
    · refine (tendsto_finsetSum (Finset.univ : Finset {p : Site × Site // p ∈ pairs L j}) fun p _ =>
        h₃ p Λ ((hΩ p).and hΛ |>.mono fun i hi => hi.1.trans hi.2)).congr fun i => ?_
      exact Finset.sum_coe_sort (pairs L j) fun p => kernelSum (Λ i) (v i) (K (Λ i) (v i)) (cut j ψ p.1) (cut j ψ p.2)
  refine ⟨fun C hC => cells_fatou hψ hψ hL hH fun j => ?_,fun j => ?_⟩
  · obtain ⟨S,Λ₀,_,h₂,h₃⟩ := key j
    obtain ⟨Ω,hΩ⟩ := one_box hv hC
    have h₄ := h₃ (fun i => Λ₀ i ∪ Ω i) (.of_forall fun i => Finset.subset_union_left)
    rw [← h₂]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto h₄ (hΩ.mono fun i hi => ?_))
    exact (kernel_pairs (hK _ _) hψ hψ hL _ (Finset.filter_subset _ _)).trans (hi _ Finset.subset_union_right)
  · obtain ⟨S,Λ₀,h₁,h₂,h₃⟩ := key j
    refine ⟨S,Λ₀,h₁,h₂.trans_le ?_,h₃⟩
    rw [double_product hψ.continuous hψ.continuous hH]
    have e (p : Site × Site) := double_product (cut_spread hψ j p.1).continuous (cut_spread hψ j p.2).continuous hH
    simp only [e]
    rw [← lintegral_finsetSum _ fun p _ => ((cut_spread hψ j p.1).continuous.measurable.comp measurable_fst).ennreal_ofReal.mul
      (((cut_spread hψ j p.2).continuous.measurable.comp measurable_snd).ennreal_ofReal.mul hH.ennreal_ofReal)]
    refine lintegral_mono fun q => ?_
    simp only [← mul_assoc,← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have hn (p : Site × Site) : ENNReal.ofReal (cut j ψ p.1 q.1)*ENNReal.ofReal (cut j ψ p.2 q.2) =
        ENNReal.ofReal (cut j ψ p.1 q.1*cut j ψ p.2 q.2) := (ENNReal.ofReal_mul ((cut_spread hψ j p.1).nonneg _)).symm
    simp only [hn]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg ((cut_spread hψ j p.1).nonneg _) ((cut_spread hψ j p.2).nonneg _),
      ← ENNReal.ofReal_mul (hψ.nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pairs_le hψ hψ hL _ (Finset.filter_subset _ _))

/-- The kernel of the outer marks. -/
def tailKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (b π : Point 2 → ℝ) (Λ : Finset Site) (n : ℕ) (y y' : ↥Λ) : ℝ :=
  1/(markUnit ν n*markUnit ν n)*weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n b)) fun c =>
    weigh (inside Λ (leg ν n b)) fun c' => walk (freeGraph betaChi_pos.le Λ) [(y,x),(x,c),(y,y'),(y',c')]

theorem tail_kernel_eq (Λ : Finset Site) (n : ℕ) : tailSum Λ ν n π b φ χ b = kernelSum Λ n (tailKernel ν b π Λ n) φ χ := by
  rw [tail_eq,armsSum,kernelSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  have e (F : ↥Λ → ↥Λ → ↥Λ → ↥Λ → ℝ) : (weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n b)) fun c =>
      weigh (inside Λ (mark ν n χ)) fun y' => weigh (inside Λ (leg ν n b)) fun c' => F x c y' c') =
      weigh (inside Λ (mark ν n χ)) fun y' => weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n b)) fun c =>
        weigh (inside Λ (leg ν n b)) fun c' => F x c y' c' :=
    (congrArg (weigh _) (funext fun x => weigh_swap _ _ _)).trans (weigh_swap _ _ _)
  rw [e,weigh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  change φ (point n y.val)/markUnit ν n*(χ (point n y'.val)/markUnit ν n*_) = _
  rw [tailKernel]
  ring

theorem tail_kernel_nonneg (hν : IsFreeBoundaryState betaChi ν) (hπ : 0 ≤ π) (hb : Leg t b) (Λ : Finset Site) (n : ℕ) (y y' : ↥Λ) :
    0 ≤ tailKernel ν b π Λ n y y' := by
  obtain ⟨M,L,hB⟩ := hb.bump
  have hU := markUnit_pos hν n
  exact mul_nonneg (by positivity) (weigh_nonneg (fun x => div_nonneg (hπ _) hU.le) fun x =>
    weigh_nonneg (fun c => leg_nonneg hν hB c.val) fun c => weigh_nonneg (fun c => leg_nonneg hν hB c.val) fun c' => walk_nonneg ..)

theorem kernel_split {Λ : Finset Site} {n L j : ℕ} {K : ↥Λ → ↥Λ → ℝ} (hψ : Spread r ψ) (hL : r ≤ L) :
    kernelSum Λ n K ψ ψ = ∑ p ∈ pairs L j, kernelSum Λ n K (cut j ψ p.1) (cut j ψ p.2) +
      ∑ p ∈ nears L j, kernelSum Λ n K (cut j ψ p.1) (cut j ψ p.2) := by
  rw [add_comm,pairs,nears,Finset.sum_filter_add_sum_filter_not]
  symm
  simp only [kernelSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul,all_pairs hψ hψ hL]

variable (W : World ν η U v)
include W

theorem slab_measurable (hπ : Continuous π) (hb : Leg t b) : Measurable fun p : Point 2 × Point 2 => slab ν U v t b π p.1 p.2 := by
  have h := field_s_measurable W hb hb
  unfold slab
  generalize (limitField ν U v t).s b b = f at h ⊢
  have hm : Measurable fun q : (Point 2 × Point 2) × Point 2 => π q.2*f q.1.1 q.2 q.1.2 :=
    (hπ.measurable.comp measurable_snd).mul (h.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- For distinct outer marks away from the site window the slab is an integrable average. -/
theorem slab_mass (hπ : Spread r π) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (h₁ : ∀ X, π X ≠ 0 → δ ≤ dist X y) (h₂ : ∀ X, π X ≠ 0 → δ ≤ dist X z) (hyz : y ≠ z) :
    mass π (fun X => (limitField ν U v t).s b b y X z) = ENNReal.ofReal (slab ν U v t b π y z) := by
  refine mass_integral hπ.nonneg (fun X _ => s_nonneg W hb hb y X z) ?_
  have hc := continuous_field_s W hb hb
  generalize (limitField ν U v t).s b b = f at hc ⊢
  let O : Set (Point 2) := {X | ‖X‖ < t ∧ y ≠ X ∧ X ≠ z}
  let S : Set (Point 2) := {X | ‖X‖ ≤ r ∧ δ ≤ dist X y ∧ δ ≤ dist X z}
  have hO : IsOpen O := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_ne_fun continuous_const continuous_id).inter (isOpen_ne_fun continuous_id continuous_const))
  have hS : IsClosed S := (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hSO : S ⊆ O := fun X hX => ⟨hX.1.trans_lt hr,fun h => by
    have := hX.2.1; rw [h,dist_self] at this; linarith only [this,hδ],fun h => by
    have := hX.2.2; rw [h,dist_self] at this; linarith only [this,hδ]⟩
  have hs (X : Point 2) (hX : π X*f y X z ≠ 0) : X ∈ S := by
    have := left_ne_zero_of_mul hX
    exact ⟨hπ.inside X this,h₁ X this,h₂ X this⟩
  have hf : ContinuousOn (fun X => π X*f y X z) O := hπ.continuous.continuousOn.mul
    (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun X hX => ⟨hy,hX.1,hz,hX.2.1,hyz,hX.2.2⟩)
  have hC : Continuous fun X => π X*f y X z :=
    hf.continuous_of_tsupport_subset hO ((closure_minimal (fun X hX => hs X hX : Function.support (fun X => π X*f y X z) ⊆ S) hS).trans hSO)
  refine hC.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
  by_contra hn
  exact hX (mem_closedBall_zero_iff.mpr (hs X hn).1)

omit W in
theorem ae_away (y : Point 2) : ∀ᵐ z : Point 2, y ≠ z := by
  have : ∀ᵐ z : Point 2, z ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
  exact this.mono fun z hz => hz.symm

/-- The site window is integrated last. -/
theorem slab_swap (hπ : Spread r π) (hφ : Spread r φ) (hχ : Spread r χ) (h₁ : Far δ π φ) (h₂ : Far δ π χ) (hb : Leg t b)
    (hr : r < t) (hδ : 0 < δ) : double φ χ (slab ν U v t b π) =
      ∫⁻ X, ENNReal.ofReal (π X)*double φ χ (fun y z => (limitField ν U v t).s b b y X z) := by
  have hs (y : Point 2) (hy : φ y ≠ 0) (z : Point 2) (hz : χ z ≠ 0) (hyz : y ≠ z) := slab_mass W hπ hb hr hδ
    ((hφ.inside y hy).trans_lt hr) ((hχ.inside z hz).trans_lt hr) (fun X hX => h₁ X y hX hy) (fun X hX => h₂ X z hX hz) hyz
  have hm := field_s_measurable W hb hb
  generalize (limitField ν U v t).s b b = f at hs hm ⊢
  have e₁ (y : Point 2) : ENNReal.ofReal (φ y)*mass χ (slab ν U v t b π y) =
      ENNReal.ofReal (φ y)*∫⁻ X, ENNReal.ofReal (π X)*mass χ (f y X) := by
    by_cases hy : φ y = 0
    · rw [hy,ENNReal.ofReal_zero,zero_mul,zero_mul]
    refine congrArg _ ?_
    have g : ∀ᵐ z, ENNReal.ofReal (χ z)*ENNReal.ofReal (slab ν U v t b π y z) =
        ENNReal.ofReal (χ z)*mass π (fun X => f y X z) := (ae_away y).mono fun z hz => by
      by_cases h : χ z = 0
      · rw [h,ENNReal.ofReal_zero,zero_mul,zero_mul]
      · rw [hs y hy z h hz]
    rw [mass,lintegral_congr_ae g]
    exact (double_swap hπ.continuous hχ.continuous (H := f y) (hm.comp (measurable_const.prodMk measurable_id))).symm
  have m₁ : Measurable fun p : Point 2 × Point 2 => mass χ (f p.1 p.2) := by
    refine Measurable.lintegral_prod_right' (f := fun q : (Point 2 × Point 2) × Point 2 =>
      ENNReal.ofReal (χ q.2)*ENNReal.ofReal (f q.1.1 q.1.2 q.2)) ?_
    exact (hχ.continuous.measurable.comp measurable_snd).ennreal_ofReal.mul (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
  rw [double,lintegral_congr e₁]
  simp only [double,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun X => lintegral_congr fun y => ?_
    exact mul_left_comm ..
  · exact ((hφ.continuous.measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hπ.continuous.measurable.comp measurable_snd).ennreal_ofReal.mul m₁)).aemeasurable

theorem both_integrable (hφ : Spread r φ) (hψ : Spread r ψ) (hf : Far δ φ ψ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    Integrable fun X => φ X*(bothMass ν U v ψ b X/16) := by
  by_cases h₀ : φ = 0
  · simp [h₀]
  have C := cast hφ h₀ hψ hψ hb hb hf hf hr hδ
  refine (C.product fun X hX => (both_continuous W (C.mark_closed hX 0) hb hδ hr).div_const 16).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
  by_contra hn
  exact hX (mem_closedBall_zero_iff.mpr (hφ.inside X (left_ne_zero_of_mul hn)))

/-- The value of the slab between separated outer marks. -/
theorem slab_value (hπ : Spread r π) (hφ : Spread r φ) (hχ : Spread r χ) (h₁ : Far δ π φ) (h₂ : Far δ π χ) (h₃ : Far δ φ χ)
    (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    double φ χ (slab ν U v t b π) = ENNReal.ofReal (∫ y, φ y*(splitMass ν U v π χ b b y/16)) ∧
      0 ≤ ∫ y, φ y*(splitMass ν U v π χ b b y/16) := by
  have key (y : Point 2) (hy : φ y ≠ 0) : mass χ (slab ν U v t b π y) = ENNReal.ofReal (splitMass ν U v π χ b b y/16) ∧
      0 ≤ splitMass ν U v π χ b b y/16 := by
    have hyt := (hφ.inside y hy).trans_lt hr
    have aπ := hπ.around h₁.symm hy
    have aχ := hχ.around h₃ hy
    have i₀ := (split_part W aπ aχ hb hb hδ hr hyt h₂).div_const 16
    let G : Point 2 × Point 2 → ℝ := fun p => π p.1*(χ p.2*(limitField ν U v t).s b b y p.1 p.2)
    have e : (fun p : Point 2 × Point 2 => π p.1*(χ p.2*bothValue ν U v b b y p.1 p.2)/16) = G := by
      funext p
      by_cases g₁ : π p.1 = 0
      · simp only [G,g₁,zero_mul,zero_div]
      by_cases g₂ : χ p.2 = 0
      · simp only [G,g₂,zero_mul,mul_zero,zero_div]
      have hne : p.1 ≠ p.2 := fun h => by
        have := h₂ _ _ g₁ g₂; rw [h,dist_self] at this; linarith only [this,hδ]
      simp only [G]
      rw [field_s hyt ((hπ.inside _ g₁).trans_lt hr) ((hχ.inside _ g₂).trans_lt hr) (aπ.ne hδ g₁).symm (aχ.ne hδ g₂).symm hne]
      ring
    rw [e] at i₀
    have e₁ (z : Point 2) : χ z*slab ν U v t b π y z = ∫ X, G (X,z) := by
      rw [slab,← integral_const_mul]
      exact integral_congr_ae (.of_forall fun X => by simp only [G]; ring)
    have i₁ : Integrable fun z => χ z*slab ν U v t b π y z := by
      simp only [e₁]
      exact i₀.integral_prod_right
    have hn (z : Point 2) : 0 ≤ slab ν U v t b π y z := integral_nonneg fun X =>
      mul_nonneg (hπ.nonneg X) (s_nonneg W hb hb y X z)
    have e₂ : ∫ z, χ z*slab ν U v t b π y z = splitMass ν U v π χ b b y/16 := by
      simp only [e₁]
      rw [← integral_prod_symm _ i₀,integral_prod _ i₀,splitMass,← integral_div]
      refine integral_congr_ae (.of_forall fun X => ?_)
      have := congrFun e
      simp only
      rw [mul_div_assoc,← integral_div,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      have h := congrFun e (X,z)
      simp only at h ⊢
      rw [← h]
      ring
    rw [← e₂]
    exact ⟨mass_integral hχ.nonneg (fun z _ => hn z) i₁,integral_nonneg fun z => mul_nonneg (hχ.nonneg z) (hn z)⟩
  refine double_mass hφ.nonneg (fun y hy => (key y hy).1) (fun y hy => (key y hy).2) ?_
  have hi := ((integral_three (both_integrable W hφ (hπ.add hχ) (h₁.symm.add h₃) hb hr hδ) (both_integrable W hφ hπ h₁.symm hb hr hδ)
    (both_integrable W hφ hχ h₃ hb hr hδ)).1).div_const 2
  refine hi.congr (.of_forall fun y => ?_)
  by_cases hy : φ y = 0
  · simp [hy]
  · simp only
    rw [bothMass_polar W (hπ.around h₁.symm hy) (hχ.around h₃ hy) hb hδ hr ((hφ.inside y hy).trans_lt hr) h₂]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
