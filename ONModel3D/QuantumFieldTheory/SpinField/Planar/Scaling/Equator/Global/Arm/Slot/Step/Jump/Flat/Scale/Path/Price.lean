module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! Read the straight motion on its entire clipped sector. For a broken front
the signed integral on its first segment is exact, so a nonnegative
density may drop the rest of the swept region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t u y b N l : ℝ}

variable {f : ℝ → ℝ → ℝ} {C L : ℝ}

theorem Radial.integral (h : Radial H p q L f) (hL : 0 < L)
    (d : ℝ → ℂ → ℝ) (hd : Measurable (Function.uncurry d)) (hC : ∀ t z, |d t z| ≤ C) :
    (∫ z in slice H p q L f, d (clock H p q f z) z) =
      ∫ t in Ioo p q, ∫ l in Ioo 0 (min L (H/sin t)), l*d t (ray t l) := by
  let g := fun z => d (clock H p q f z) z
  have hg : Measurable g := hd.comp (h.toMotion.measurable_clock.prodMk measurable_id')
  have ha : MeasurableSet (slice H p q L f) :=
    h.toMotion.measurable_region.inter (measurableSet_lt measurable_norm measurable_const)
  refine (jacobian h.start h.stop hL (fun _ _ => min_le_left _ _) ha
    (fun _ hl _ ht => h.slice_iff hl ht) hg (fun _ => hC _ _)).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have ht' := Ioo_subset_Ico_self ht
  have ha' := h.angles (Ico_subset_Icc_self ht')
  have hl' := (h.slice_iff hl.1
    (show t ∈ Ioo (-π) π from ⟨(neg_lt_zero.mpr pi_pos).trans ha'.1,ha'.2⟩)).mpr ⟨ht',hl.2⟩
  have hc := (h.clock_backward hl.1
    (show t ∈ Ioo (-π) π from ⟨(neg_lt_zero.mpr pi_pos).trans ha'.1,ha'.2⟩) hl').2
  simp only [g,hc]

theorem straight_integral (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ π/2) (hH : 0 < H)
    (d : ℝ → ℂ → ℝ) (hd : Measurable (Function.uncurry d)) (hC : ∀ t z, |d t z| ≤ C) :
    (∫ z in region H p q straight, d (clock H p q straight z) z) =
      ∫ t in Ioo p q, ∫ l in Ioo 0 (H/sin t), l*d t (ray t l) := by
  have h := straight_motion hp hpq hq H
  have hs : 0 < sin p := sin_pos_of_pos_of_lt_pi hp
    (hpq.trans_lt (hq.trans_lt (half_lt_self pi_pos)))
  let L := H/sin p
  have hR : Radial H p q L straight :=
    ⟨h,hp,hq,fun _ _ _ _ _ => rfl,fun _ _ _ _ => le_rfl⟩
  have hl (t : ℝ) (ht : t ∈ Icc p q) : H/sin t ≤ L :=
    div_le_div_of_nonneg_left hH.le hs (strictMonoOn_sin.monotoneOn
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hp.le,hpq.trans hq⟩
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (hp.le.trans ht.1),ht.2.trans hq⟩ ht.1)
  have he : slice H p q L straight = region H p q straight := by
    apply inter_eq_left.mpr
    intro z hz
    obtain ⟨ht,hz'⟩ := h.hit hz
    let t := clock H p q straight z
    obtain ⟨ht₀,htπ⟩ := hR.angles ht
    have ha := sin_pos_of_pos_of_lt_pi ht₀ htπ
    let u := z.im/sin t
    have hu : 0 < u := div_pos hz.1.1 ha
    have hv : u < H/sin t := div_lt_div_of_pos_right hz.1.2 ha
    have hz'': ray t u = z := by
      have hy : (ray t u).im = z.im := div_mul_cancel₀ _ ha.ne'
      refine Complex.ext ?_ hy
      rw [← straight_front ⟨ht₀,htπ⟩,hy]
      exact hz'
    change ‖z‖ < L
    rw [← hz'',ray_norm _ hu.le]
    exact hv.trans_le (hl t ht)
  rw [← he,hR.integral (div_pos hH hs) d hd hC]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => by
    rw [min_eq_right (hl _ (Ioo_subset_Icc_self ht))]

theorem bend_integral (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 0 < N) (hH : N ≤ H)
    (hp : 1/10 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1/5) (d : ℝ → ℂ → ℝ)
    (hd : Measurable (Function.uncurry d)) (hC : ∀ t z, |d t z| ≤ C) (hn : ∀ t z, 0 ≤ d t z) :
    (∫ t in Ioo p q, ∫ l in Ioo 0 N, l*d t (ray t l)) ≤
      ∫ z in region H p q (bend b N), d (clock H p q (bend b N) z) z := by
  have h := bend_motion hb hN hp hpq hq H
  have hR : Radial H p q N (bend b N) := by
    refine ⟨h,by linarith only [hp],by linarith only [hq,pi_gt_three],?_,?_⟩
    · intro t ht y hy hl
      obtain ⟨h₀,h₁,h₂⟩ := bend_angles hb (Icc_subset_Icc hp hq ht)
      exact bend_eq_straight h₀ h₁ (h₂.trans (half_lt_self pi_pos)) hy.1 hl
    exact fun _ _ _ _ => le_max_left _ _
  have ht (t : ℝ) (hu : t ∈ Ioo p q) : min N (H/sin t) = N := by
    obtain ⟨ha,hb'⟩ := hR.angles (Ioo_subset_Icc_self hu)
    exact min_eq_left ((le_div_iff₀ (sin_pos_of_pos_of_lt_pi ha hb')).mpr
      ((mul_le_of_le_one_right hN.le (sin_le_one t)).trans hH))
  let F := fun z => d (clock H p q (bend b N) z) z
  have : IsFiniteMeasure (volume.restrict (region H p q (bend b N))) :=
    isFiniteMeasure_restrict.mpr h.path.window.bounded.measure_lt_top.ne
  have hi : IntegrableOn F (region H p q (bend b N)) :=
    Integrable.of_bound (hd.comp (h.measurable_clock.prodMk measurable_id')).aestronglyMeasurable C
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _ _)
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall fun _ => hn _ _)
    (.of_forall fun _ hz => inter_subset_left (s := region H p q (bend b N))
      (t := {z : ℂ | ‖z‖ < N}) hz))
  rw [← show slice H p q N (bend b N) = region H p q (bend b N) ∩ {z | ‖z‖ < N} from rfl,
    hR.integral hN d hd hC]
  apply le_of_eq
  exact setIntegral_congr_fun measurableSet_Ioo (fun t hu => by rw [ht t hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
