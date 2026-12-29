module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
public import UniqueCFT.Entropy.Repair.Reverse
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A disk at an interior point of the moving ray fits between the
origin and the upper cut. The horizontal seam has zero angular measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

theorem acute (hb : b ∈ Ioc (0:ℝ) (1/100)) : b ∈ Ioo 0 (π/2) :=
  ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩

theorem profile (H b : ℝ) : Profile H (Path.straight b) := by
  convert Profile.affine H 0 (cot b) using 1
  ext y
  simp [Path.straight,mul_comm]

/-- The finite front evaluated in the arc length coordinate. -/
def read (S : Finset Sweep.Site → ℝ) (T H A b l : ℝ) :=
  inside S (J T H 0 A (Path.straight b)) (Path.ray b l)

theorem measurable_read (S : Finset Sweep.Site → ℝ) (T H A b : ℝ) :
    Measurable (read S T H A b) :=
  measurable_inside S (K := fun _ => J T H 0 A (Path.straight b))
    (measurable_snd (measurable_J T H 0 A (profile H b).1))
    (Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_id'.mul_const _).prodMk (measurable_id'.mul_const _)))

theorem integrable_read (hs : SiteBound S M) (T H A b u v : ℝ) :
    IntegrableOn (read S T H A b) (Ioo u v) :=
  Integrable.of_bound (measurable_read S _ _ _ _).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hs _ _)

private def chamber (T H A b : ℝ) :=
  J T H 0 A (Path.straight b) ∪ {z : ℂ | z.im = 0 ∧ 0 < z.re}

private theorem fill (S : Finset Sweep.Site → ℝ) (T H A b l : ℝ) :
    read S T H A b l = inside S (chamber T H A b) (Path.ray b l) := by
  apply integral_congr_ae
  filter_upwards [ae_avoid_line (Path.ray b l) 0 1 0 (.inr one_ne_zero)] with a ha
  apply lower_congr S
  intro i hi
  have hn : (Path.ray b l + rotation a (embed i)).im ≠ 0 := by
    simpa only [zero_mul,one_mul,zero_add] using ha i hi
  exact (or_iff_left (fun h => hn h.1)).symm

private theorem coords (b l : ℝ) (z : ℂ) :
    (rotation (Circle.exp b) z + Path.ray b l).re = (l+z.re)*cos b - z.im*sin b ∧
    (rotation (Circle.exp b) z + Path.ray b l).im = (l+z.re)*sin b + z.im*cos b := by
  simp only [Path.ray,rotation_apply,Circle.coe_exp,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  constructor <;> ring

private theorem line (hb : b ∈ Ioo 0 (π/2)) (x : ℝ) :
    Path.straight b (x*sin b) = x*cos b := by
  rw [Path.straight,cot_eq_cos_div_sin,mul_assoc,mul_div_cancel₀ _ (acute_sine hb).ne']

private theorem below (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2)) (hl : l ∈ Ioo 0 N)
    (hT : N ≤ T) (w : ℂ) (hw : w ∈ Step.halfDisk (min l (N-l)/2)) :
    rotation (Circle.exp b) w + Path.ray b l ∈ chamber T (N*sin b) A b := by
  have hn := hw.1
  rw [Metric.mem_ball,dist_zero_right] at hn
  have hi : w.im < 0 := hw.2
  have hr := (Complex.abs_re_le_norm w).trans_lt hn
  have hx : 0 < l+w.re := by linarith only [hr,neg_le_abs w.re,min_le_left l (N-l),hl.1]
  have hu : l+w.re < N := by linarith only [hr,le_abs_self w.re,min_le_right l (N-l),hl.2]
  have hy : -T < w.im := by
    linarith only [(Complex.abs_im_le_norm w).trans_lt hn,neg_le_abs w.im,
      min_le_left l (N-l),hl.1,hl.2,hT]
  have hs := acute_sine hb
  have hc := acute_cosine hb
  have hp : 0 < (l+w.re)*cos b - w.im*sin b :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos hi hs).trans (mul_pos hx hc))
  have he := add_lt_of_neg_right ((l+w.re)*sin b) (mul_neg_of_neg_of_pos hi hc)
  simp only [chamber,J,D,U,mem_union,mem_ofPred_eq,(coords b l w).1,(coords b l w).2,
    zero_mul,sub_zero]
  rcases lt_trichotomy ((l+w.re)*sin b + w.im*cos b) 0 with h|h|h
  · refine .inl (.inl ⟨?_,h,(neg_lt_zero.mpr ha).trans hp⟩)
    have hv := mul_le_mul_of_nonpos_left (cos_le_one b) hi.le
    linarith only [hy,hv,mul_pos hx hs]
  · exact .inr ⟨h,hp⟩
  refine .inl (.inr ⟨h,he.trans (mul_lt_mul_of_pos_right hu hs),?_⟩)
  have hf : 0 < cot b := by rw [cot_eq_cos_div_sin]; exact div_pos hc hs
  have hg : Path.straight b ((l+w.re)*sin b+w.im*cos b) < Path.straight b ((l+w.re)*sin b) :=
    mul_lt_mul_of_pos_right he hf
  rw [line hb] at hg
  exact hg.trans (by linarith only [mul_neg_of_neg_of_pos hi hs])

private theorem above (hb : b ∈ Ioo 0 (π/2)) (hl : l ∈ Ioo 0 N)
    (w : ℂ) (hw : w ∈ Step.halfDisk (min l (N-l)/2)) :
    rotation (-Circle.exp b) w + Path.ray b l ∉ chamber T H A b := by
  have hn := hw.1
  rw [Metric.mem_ball,dist_zero_right] at hn
  have hi : w.im < 0 := hw.2
  have hr := (Complex.abs_re_le_norm w).trans_lt hn
  have hx : 0 < l+(-w).re := by
    rw [Complex.neg_re]
    linarith only [hr,le_abs_self w.re,min_le_left l (N-l),hl.1]
  have hs := acute_sine hb
  have hc := acute_cosine hb
  have he := mul_pos (neg_pos.mpr hi) hc
  have hu : (l+(-w).re)*sin b < (l+(-w).re)*sin b+(-w).im*cos b :=
    lt_add_of_pos_right _ he
  have hy := (mul_pos hx hs).trans hu
  have hr' : rotation (-Circle.exp b) w = rotation (Circle.exp b) (-w) := by
    simp [rotation_apply,Circle.coe_neg]
  rw [hr']
  simp only [chamber,J,D,U,mem_union,mem_ofPred_eq,(coords b l (-w)).1,(coords b l (-w)).2]
  rintro ((⟨_,h,_⟩|⟨_,_,h⟩)|⟨h,_⟩)
  · exact hy.not_gt h
  · have hf : 0 < cot b := by rw [cot_eq_cos_div_sin]; exact div_pos hc hs
    have hg : Path.straight b ((l+(-w).re)*sin b) <
        Path.straight b ((l+(-w).re)*sin b+(-w).im*cos b) := mul_lt_mul_of_pos_right hu hf
    rw [line hb] at hg
    exact (sub_lt_self _ (show 0 < (-w).im*sin b from mul_pos (neg_pos.mpr hi) hs)).not_ge
      (hg.trans h).le
  · exact hy.ne' h

theorem disk (hs : StripEntropy S M) (he : ExteriorDecay S) (ha : 0 < A)
    (hb : b ∈ Ioo 0 (π/2)) (hl : l ∈ Ioo 0 N) (hT : N ≤ T) :
    |read S T (N*sin b) A b l| ≤ Erase.B S (min l (N-l)/2) := by
  rw [fill]
  have hm : MeasurableSet (chamber T (N*sin b) A b) :=
    (measurable_J T _ _ A (profile (N*sin b) b).1).union
      ((measurableSet_eq_fun Complex.measurable_im measurable_const).inter
        (measurableSet_lt measurable_const Complex.measurable_re))
  exact lower_half_abs hs.submod hs.site he hm (Circle.exp b)
    (below ha hb hl hT) (above hb hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
