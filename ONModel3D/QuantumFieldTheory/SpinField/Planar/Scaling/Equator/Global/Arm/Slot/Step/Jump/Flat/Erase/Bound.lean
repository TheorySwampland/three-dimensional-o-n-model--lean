module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Definition
import Mathlib.Tactic.Linarith

/-! Delete the deep extension by comparing two horizontal front totals.
Only the two exposed half-disk tails contribute to the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b L r w t e d K : ℝ}

open scoped Interval

def B (S : Finset Sweep.Site → ℝ) (s : ℝ) :=
  TwoSided.pressure S (Step.halfDisk s) 0

def tail (S : Finset Sweep.Site → ℝ) (r : ℝ) := ∫ s in Ioi r, B S s

theorem B_nonneg (hs : StripEntropy S b) (he : ExteriorDecay S) (s : ℝ) :
    0 ≤ B S s :=
  (abs_nonneg _).trans (Lo_half hs.submod hs.site he
    ⟨pi_div_two_pos,le_rfl⟩ (le_refl s))

theorem integrable_B (hs : StripEntropy S b) (he : ExteriorDecay S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    IntegrableOn (B S) (Ioi 0) := by
  have hi := integrable_ray_bound hK one_pos
  simp only [mul_one] at hi
  have hm : Measurable (B S) := by
    refine measurable_pressure S (K := Step.halfDisk) ?_ measurable_const
    exact (measurableSet_lt (measurable_snd.dist measurable_const) measurable_fst).inter
      (measurable_snd measurable_flat)
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (B_nonneg hs he x)]
  exact hh x hx

theorem split {f : ℝ → ℝ} {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hi : IntegrableOn f (Ioo a c)) :
    (∫ x in Ioo a b, f x) + (∫ x in Ioo b c, f x) = ∫ x in Ioo a c, f x := by
  have hu := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hb))
  have hv := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr
    (hi.mono_set (Ioo_subset_Ioo_left ha))
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_of_le (ha.trans hb)]
  exact intervalIntegral.integral_add_adjacent_intervals hu hv

theorem ceiling (hs : StripEntropy S b) (he : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hw : 0 < w) :
    stripRate S w ≤ stripCeiling S := by
  have ht := flatRead_integral_limit hs hφ he hK hh
  have hu : BddAbove (stripRate S '' Ioi 0) := by
    refine ⟨2 * ∫ x in Ioi 0, Lo S (π/2) x,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop v] with z hz
    exact hs.monotone hv ((show 0 < v from hv).trans_le hz) hz
  exact le_csSup hu ⟨w,hw,rfl⟩

theorem right_lower (hs : StripEntropy S b) (he : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) (ht : t ≤ e) (L : ℝ) :
    stripCeiling S / 2 - tail S r ≤ ∫ x in Ioo 0 r, p S L r r t e x := by
  have hi := integrable_Lo hs.submod hs.site he hK hh ⟨pi_div_two_pos,le_refl _⟩
  have hl := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hb := (integrable_B hs he hK hh).mono_set (Ioi_subset_Ioi hr.le)
  have ha : (∫ y in Ioi r, Lo S (π/2) y) ≤ tail S r :=
    setIntegral_mono_on hl hb measurableSet_Ioi fun y _ =>
      (le_abs_self _).trans (Lo_half hs.submod hs.site he ⟨pi_div_two_pos,le_rfl⟩ le_rfl)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi hl
  rw [intervalIntegral.integral_of_le hr.le,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_Lo_right hs hφ he hK hh] at hsplit
  have ht' := intervalIntegral.integral_comp_sub_left (a := 0) (b := r)
    (Lo S (π/2)) r
  rw [sub_zero,sub_self,intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_of_le hr.le] at ht'
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← ht',← setIntegral_congr_set Ioo_ae_eq_Ioc] at hsplit
  have ht'' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
    (hi.mono_set Ioo_subset_Ioi_self)).comp_sub_left r
  rw [sub_zero,sub_self] at ht''
  have hu := ht''.symm
  refine le_trans (b := ∫ x in Ioo 0 r, Lo S (π/2) (r-x)) (by linarith only [hsplit,ha]) ?_
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mp hu)
    (integrable_p hs.site _ _ _ _ _ _ _) measurableSet_Ioo ?_
  intro x hx
  have hm : Measurable (graph r r t e) :=
    (measurable_height r t e).comp (measurable_const.sub measurable_id')
  let A := (fun z : ℂ => z + Complex.mk (-e) 0) ⁻¹' front (L+r) (graph r r t e)
  have hA : MeasurableSet A :=
    (measurable_front _ hm).preimage (measurable_id'.add measurable_const)
  have hsub : A ⊆ sharp (π/2) := by
    intro z hz
    change (-(z.im+0) ∈ Ioo 0 (L+r) ∧
      -graph r r t e (-(z.im+0)) < z.re + -e) at hz
    have htop : graph r r t e (-(z.im+0)) ≤ e := by
      unfold graph height
      split
      · exact ht
      exact le_rfl
    change z.im < 0 ∧ sin (π/2)*z.re > cos (π/2)*z.im
    rw [sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul]
    exact ⟨by linarith only [hz.1.1],by linarith only [htop,hz.2]⟩
  rw [turn S,show graph r r t e (r-x) = e by
    rw [graph,sub_sub_cancel,height]
    split
    · rename_i hbad
      linarith only [hx.1,hr,hbad]
    exact rfl]
  have hv := inside_translate (A := A) (B := front (L+r) (graph r r t e)) S
    (Complex.mk (-e) 0) (fun _ => Iff.rfl) (Complex.mk 0 (-(r-x)))
  rw [show Complex.mk 0 (-(r-x)) + Complex.mk (-e) 0 = Complex.mk (-e) (-(r-x)) by
    apply Complex.ext <;> simp] at hv
  have hs' := Lo_slant hφ (π/2) (r-x)
  simp only [cos_pi_div_two,sin_pi_div_two,neg_zero,zero_mul,neg_mul,one_mul] at hs'
  rw [← hs']
  exact (rootCost_antitone hs.submod hs.site hA (measurable_sharp _) hsub _).trans_eq hv.symm


theorem flat_price (S : Finset Sweep.Site → ℝ) (r d e x : ℝ) :
    p S r r d e e x = flatRead S (r+d) (d-x) := by
  rw [turn S]
  have hz : graph r d e e = (fun _ => e) := by
    ext y
    simp [graph,height]
  rw [hz]
  have he (z : ℂ) : z + Complex.mk (-e) 0 ∈ front (r+d) (fun _ => e) ↔
      z ∈ front (r+d) 0 := by
    change (-(z.im+0) ∈ Ioo 0 (r+d) ∧ -e < z.re + -e) ↔
      (-z.im ∈ Ioo 0 (r+d) ∧ -(0:ℝ) < z.re)
    rw [add_zero,neg_zero]
    exact and_congr Iff.rfl (by constructor <;> intro h <;> linarith only [h])
  have ht := inside_translate S _ he (Complex.mk 0 (-(d-x)))
  rw [show Complex.mk 0 (-(d-x)) + Complex.mk (-e) 0 = Complex.mk (-e) (-(d-x)) by
    apply Complex.ext <;> simp] at ht
  exact ht

theorem straight_le (hs : StripEntropy S b) (he : ExteriorDecay S)
    {x : ℝ} (hx : x ∈ Ioo 0 ((d-r)/2)) :
    p S r r d e e x ≤ B S (x+r) := by
  refine lower_half_le hs.submod hs.site he (measurable_D _ _ _ _ _) 1 ?_
  intro z hz
  have hz₁ : ‖z‖ < x+r := by simpa only [Metric.mem_ball,dist_zero_right] using hz.1
  have hz₂ : z.im < 0 := hz.2
  have hz₃ := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz₁)
  have ha : rotation 1 z = z := by simp
  rw [ha]
  unfold height
  simp only [ite_self]
  change -r < z.re + x ∧ z.re + x < d ∧ z.im + e < height r e e (z.re+x)
  simp only [height,ite_self]
  exact ⟨by linarith only [hz₃.1],by linarith only [hz₃.2,hx.2],by linarith only [hz₂]⟩

theorem right_upper (hs : StripEntropy S b) (he : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) (hL : r < L)
    (hd : r ≤ d) (t e : ℝ) : (∫ x in Ioo 0 d, p S L r d t e x) ≤
      stripCeiling S / 2 + tail S r := by
  let u := (d-r)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hd]
  have hud : u ≤ d := by unfold u; linarith only [hr,hd]
  have hw : 0 < r+d := by linarith only [hr,hd]
  have ht := integrable_p hs.site r r d e e 0 d
  have hj : (∫ x in Ioo 0 d, p S L r d t e x) ≤ ∫ x in Ioo 0 d, p S r r d e e x := by
    apply setIntegral_mono_on (integrable_p hs.site _ _ _ _ _ _ _) ht measurableSet_Ioo
    intro x hx
    have hh' : D r r d e e ⊆ D L r d t e := by
      intro z hz
      have hw := hz.1
      have h : ¬z.re < -r := not_lt.mpr hw.le
      refine ⟨(neg_lt_neg hL).trans hw,hz.2.1,?_⟩
      have hy := hz.2.2
      change z.im < height r t e z.re
      rw [height]
      split
      · contradiction
      simpa only [height,ite_self] using hy
    have hn : ¬ x < -r := not_lt.mpr ((neg_nonpos.mpr hr.le).trans hx.1.le)
    unfold p
    simp only [height,hn,ite_false]
    exact inside_antitone hs.submod hs.site (measurable_D _ _ _ _ _) (measurable_D _ _ _ _ _) hh' _
  have hi := (integrable_B hs he hK hh).mono_set (Ioi_subset_Ioi hr.le)
  have hb : IntegrableOn (B S) (Ioo r (u+r)) := hi.mono_set Ioo_subset_Ioi_self
  have hb' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show r ≤ u+r by linarith only [hu])).mpr hb).comp_add_right r
  rw [sub_self,add_sub_cancel_right] at hb'
  have h₁ : (∫ x in Ioo 0 u, p S r r d e e x) ≤ tail S r := by
    refine le_trans (setIntegral_mono_on (ht.mono_set (Ioo_subset_Ioo_right hud))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mp hb') measurableSet_Ioo
      (fun x hx => straight_le (e := e) hs he hx)) ?_
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_comp_add_right,zero_add,intervalIntegral.integral_of_le
        (by linarith only [hu] : r ≤ u+r),← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_set hi (Eventually.of_forall (fun x => B_nonneg hs he x))
      (Eventually.of_forall fun x hx => hx.1)
  have h₂ : (∫ x in Ioo u d, p S r r d e e x) = stripRate S (r+d) / 2 := by
    rw [show p S r r d e e = _ from funext (flat_price S r d e)]
    have hy := intervalIntegral.integral_comp_sub_left (a := u) (b := d) (flatRead S (r+d)) d
    rw [sub_self,show d-u = (r+d)/2 by unfold u; ring,intervalIntegral.integral_of_le hud,
      intervalIntegral.integral_of_le (half_pos hw).le] at hy
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,hy,← setIntegral_congr_set Ioo_ae_eq_Ioc,
      flatRead_integral hs hφ hw]
    ring
  rw [← split hu hud ht] at hj
  linarith only [hj,h₁,h₂,ceiling hs he hφ hK hh hw]


theorem bound (hs : StripEntropy S b) (he : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) (hL : r < L)
    (hd : r ≤ d) (ht : t ≤ e) :
    (∫ x in Ioo (-L) (-r), (p S L r r t e x - p S L r d t e x)) ≤
      2 * ∫ s in Ioi r, pressure S (Step.halfDisk s) 0 := by
  let f := p S L r r t e
  let g := p S L r d t e
  have hf (a b : ℝ) : IntegrableOn f (Ioo a b) := integrable_p hs.site _ _ _ _ _ _ _
  have hg (a b : ℝ) : IntegrableOn g (Ioo a b) := integrable_p hs.site _ _ _ _ _ _ _
  have hleft : -L ≤ -r := (neg_lt_neg hL).le
  have h₀ := (neg_lt_zero.mpr hr).le
  have hs' : 0 < L+r := by linarith only [hr,hL]
  have hd' : 0 < L+d := by linarith only [hs',hd]
  have hrate := hs.monotone hs' hd' (add_le_add_right hd L)
  rw [← total hs hs' r t e,← total hs hd' r t e,
    ← split (hleft.trans h₀) hr.le (hf _ _),← split (hleft.trans h₀) (hr.le.trans hd) (hg _ _),
    ← split hleft h₀ (hf _ _),← split hleft h₀ (hg _ _)] at hrate
  have hcommon : (∫ x in Ioo (-r) 0, g x) ≤ (∫ x in Ioo (-r) 0, f x) :=
    setIntegral_mono_on (hg _ _) (hf _ _) measurableSet_Ioo fun x _ => mono hs.submod hs.site _ _ _ _ x hd
  have hab := right_lower hs he hφ hK hh hr ht L
  have hcd := right_upper hs he hφ hK hh hr hL hd t e
  rw [integral_sub (hf _ _) (hg _ _)]
  change (∫ x in Ioo (-L) (-r), f x) - (∫ x in Ioo (-L) (-r), g x) ≤ 2 * tail S r
  unfold f g at *
  linarith only [hrate,hcommon,hab,hcd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase
end
