module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Sorting
public import NonzeroQFT.AngularMiddleLimit
public import NonzeroQFT.AngularHeightGrowth

/-! The real-edge bounds in (11) of the angular argument suffice on
a separate rectangle at every height. The cutoffs and their underlying
operators need not be the same on two rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set Metric Complex NonzeroQFT Filter
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)

def window (w b : ℝ) : Set ℂ := {z | |z.re| < w ∧ |z.im| < b + 1}

def pane (w b : ℝ) : Set ℂ := {z | |z.re| < w ∧ |z.im| ≤ b + 1}

variable {p : ℝ → ℂ} {w b D : ℝ} {F : ℕ → ℂ → ℂ}

theorem window.isOpen (w b : ℝ) : IsOpen (window w b) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem window.convex (w b : ℝ) : Convex ℝ (window w b) := by
  have he : window w b = (Complex.re ⁻¹' ball 0 w) ∩ (Complex.im ⁻¹' ball 0 (b+1)) := by
    ext z
    simp [window]
  rw [he]
  exact ((convex_ball (0 : ℝ) w).linear_preimage reCLM.toLinearMap).inter
    ((convex_ball (0 : ℝ) (b+1)).linear_preimage imCLM.toLinearMap)

theorem window.ball_subset (w : ℝ) (hb : 0 < b) : ball 0 (min w 1) ⊆ window w b := by
  intro z hz
  have ht := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  exact ⟨(abs_re_le_norm _).trans_lt ht.1,
    (abs_im_le_norm _).trans_lt (ht.2.trans (lt_add_of_pos_left _ hb))⟩

theorem window.subset (w b : ℝ) : window w b ⊆ pane w b :=
  fun _ hz => ⟨hz.1,hz.2.le⟩

theorem window.real (hb : 0 < b) {s : ℝ} (hs : |s| < w) : (s : ℂ) ∈ window w b :=
  ⟨hs, by simp [show 0 < b+1 by positivity]⟩

/-- Only simultaneous real trace and complex size estimates enter the argument. -/
structure WindowCutoff (p : ℝ → ℂ) (w b D : ℝ) (F : ℕ → ℂ → ℂ) : Prop where
  nonneg : 0 ≤ D
  diff : ∀ j z, z ∈ pane w b → DifferentiableAt ℂ (F j) z
  initial : ∀ z ∈ pane w b, ‖F 0 z‖ ≤ D
  step : ∀ j z, z ∈ pane w b → ‖F (j+1) z - F j z‖ ≤ D * 4^j
  edge : ∀ j (x : ℝ), |x| < w → ‖F (j+1) x - F j x‖ ≤
    D * 4^j * Real.exp (-Real.exp (4^j))
  trace : ∀ (x : ℝ), |x| < w → Tendsto (fun j => F j x) atTop (𝓝 (p x))

namespace WindowCutoff

theorem analytic (h : WindowCutoff p w b D F) (hw : 0 < w) (hb : 0 < b) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (window w b) ∧
      TendstoLocallyUniformlyOn F G atTop (window w b) := by
  apply exists_angular_cutoff_limit_of_real (window.isOpen w b) (window.convex w b)
    (lt_min hw one_pos) (window.ball_subset w hb)
    (fun j z hz => (h.diff j z (window.subset w b hz)).differentiableWithinAt)
    h.nonneg (show (0 : ℝ) ≤ 4 by norm_num) one_pos one_pos
  · exact Eventually.of_forall fun j z hz => h.step j z (window.subset w b hz)
  · exact Eventually.of_forall fun j x hx => by
      simpa only [one_mul] using h.edge j x (lt_min_iff.mp hx).1

theorem identify (h : WindowCutoff p w b D F) (hw : 0 < w) (hb : 0 < b)
    {a : ℝ} (ha : 0 < a) {G : ℂ → ℂ}
    (hg : DifferentiableOn ℂ G (window w a))
    (he : ∀ x : ℝ, |x| < w → G x = p x) :
    TendstoLocallyUniformlyOn F G atTop (window w b ∩ window w a) := by
  apply tendstoLocallyUniformlyOn_angular_cutoff_of_real
    ((window.isOpen w b).inter (window.isOpen w a))
    ((window.convex w b).inter (window.convex w a)) (lt_min hw one_pos)
    (subset_inter (window.ball_subset w hb) (window.ball_subset w ha))
    (fun j z hz => (h.diff j z (window.subset w b hz.1)).differentiableWithinAt)
    (hg.mono inter_subset_right) h.nonneg (show (0 : ℝ) ≤ 4 by norm_num) one_pos one_pos
  · exact Eventually.of_forall fun j z hz => h.step j z (window.subset w b hz.1)
  · exact Eventually.of_forall fun j x hx => by
      simpa only [one_mul] using h.edge j x (lt_min_iff.mp hx).1
  · intro x hx
    rw [he x (lt_min_iff.mp hx).1]
    exact h.trace x (lt_min_iff.mp hx).1

/-- A common real trace identifies all the locally uniform limits, including
those obtained with different operator cutoffs at different heights. -/
theorem glue (hw : 0 < w)
    {A : Ioi (0 : ℝ) → ℝ} {u : Ioi (0 : ℝ) → ℕ → ℂ → ℂ}
    (h : ∀ b, WindowCutoff p w b.val (A b) (u b)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (angularVerticalStrip 0 w) ∧
      (∀ x : ℝ, |x| < w → G x = p x) ∧
      ∀ b, TendstoLocallyUniformlyOn (u b) G atTop (window w b.val) := by
  choose g hd hl using fun b => (h b).analytic hw b.property
  have he (b : Ioi (0 : ℝ)) (x : ℝ) (hx : |x| < w) : g b x = p x :=
    tendsto_nhds_unique ((hl b).tendsto_at (window.real b.property hx)) ((h b).trace x hx)
  let a (z : ℂ) : Ioi (0 : ℝ) := ⟨|z.im|+1, by change 0 < |z.im|+1; positivity⟩
  let G (z : ℂ) := g (a z) z
  have ha {z : ℂ} (hz : |z.re| < w) : z ∈ window w (a z).val :=
    ⟨hz, by change |z.im| < |z.im|+1+1; linarith⟩
  have agree (b : Ioi (0 : ℝ)) : EqOn (g b) G (window w b.val) := by
    intro z hz
    exact tendsto_nhds_unique ((hl b).tendsto_at hz)
      (((h b).identify hw b.property (a z).property (hd (a z)) (he (a z))).tendsto_at
        ⟨hz, ha hz.1⟩)
  refine ⟨G, ?_, fun x hx => he (a x) x hx, fun b => (hl b).congr_right (agree b)⟩
  intro z hz
  have hmem := (window.isOpen w (a z).val).mem_nhds
    (ha (z := z) (by simpa [angularVerticalStrip] using hz))
  apply DifferentiableAt.differentiableWithinAt
  apply ((hd (a z)).differentiableAt hmem).congr_of_eventuallyEq
  filter_upwards [hmem] with z' hz' using (agree (a z) hz').symm

/-- The same dyadic estimate applies on a translated rectangle of either
orientation. The wider rectangle shared by both has real half-width w. -/
theorem at_height (h : WindowCutoff p w b D F)
    (hw : 0 < w) (hb : 0 < b) {freq s sign : ℝ}
    (hf : 0 < freq) (he : freq * (w/2) = Real.pi/2)
    (hs : |s| < w/2) (hsig : |sign| = 1)
    {G : ℂ → ℂ} (hlim : TendstoLocallyUniformlyOn F G atTop (window w b)) :
    ‖G ((s : ℂ) + ((sign*b : ℝ) : ℂ)*I)‖ ≤
      D * (1 + 20*(1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) := by
  let line (z : ℂ) := (s : ℂ) + (sign : ℂ)*z
  have hline : Differentiable ℂ line :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hmap : MapsTo line (closure (angularRectangle (w/2) (b+1))) (pane w b) := by
    have hsub : closure (angularRectangle (w/2) (b+1)) ⊆
        {z | z.re ∈ Icc (-(w/2)) (w/2) ∧ z.im ∈ Icc 0 (b+1)} :=
      closure_minimal (fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im))
    intro z hz
    obtain ⟨hr,hi⟩ := hsub hz
    simp [pane,line,abs_mul,hsig,abs_of_nonneg hi.1,hi.2]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,hsig,one_mul]
    linarith [abs_le.mpr hr]
  have hpt : line (b*I) ∈ window w b := by
    simp [line,window,abs_mul,hsig,abs_of_pos hb]
    linarith
  rw [ofReal_mul, mul_assoc]
  apply angular_cutoff_limit_at_height (half_pos hw) hf he hb h.nonneg
    (fun j z => F j (line z)) (hlim.tendsto_at hpt) (h.initial _ (window.subset w b hpt))
  · intro j
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (((h.diff (j+1) _ (hmap hz)).comp z (hline z)).sub
      ((h.diff j _ (hmap hz)).comp z (hline z))).differentiableWithinAt
  · exact fun j z hz => h.step j _ (hmap (frontier_subset_closure hz))
  · intro j z hz him
    have hzr : ((line z).re : ℂ) = line z := by
      apply Complex.ext
      · rfl
      · simp [line,him]
    simpa only [hzr] using h.edge j (line z).re (hmap (frontier_subset_closure hz)).1

/-- The angular strip estimate (12), with no assumed continuation off the
real axis. There is a different cutoff family at each positive height. -/
theorem strip {q₀ c M C t₀ : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (h : ∀ b : ℝ, 0 < b → ∃ (B : ℝ) (u : ℕ → ℂ → ℂ), 0 ≤ B ∧
      B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3) ∧
      WindowCutoff p w b (6*M^2*(angularCutoffRatio q₀ c * B)) u) :
    StripAt p 0 := by
  choose B u hB hsize hcut using fun b : Ioi (0 : ℝ) => h b b.property
  obtain ⟨G,hd,he,hl⟩ := glue hw hcut
  have hsub : MapsTo Complex.ofReal (Icc (-(w/2)) (w/2)) (angularVerticalStrip 0 w) := by
    intro x hx
    change |(x : ℂ).re - 0| < w
    rw [ofReal_re,sub_zero]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hw)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn.comp continuous_ofReal.continuousOn hsub)
  have hf : 0 < Real.pi/w := div_pos Real.pi_pos hw
  have hfreq : Real.pi/w * (w/2) = Real.pi/2 := by field_simp
  have hr (x : ℝ) (hx : |x-0| < w/2) : ‖G x‖ ≤ K := by
    rw [sub_zero] at hx
    exact hK x (abs_le.mp hx.le)
  obtain ⟨D,hD,hval⟩ := angularStrip_growth_of_signed_heights
    (q₀ := q₀) (c := c) (M := M) hC ht₀ hf hr
    (fun s b hs hb sign hsig => ⟨B ⟨b,hb⟩,hB _,hsize _,
      (hcut ⟨b,hb⟩).at_height hw hb hf hfreq (by simpa using hs) hsig (hl _)⟩)
  refine ⟨w/2,D,G,half_pos hw,hD,hd.mono ?_,?_,hval⟩
  · exact fun _ hz => lt_trans hz (half_lt_self hw)
  · intro x hx
    rw [sub_zero] at hx
    exact he _ (hx.trans (half_lt_self hw))

end WindowCutoff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
