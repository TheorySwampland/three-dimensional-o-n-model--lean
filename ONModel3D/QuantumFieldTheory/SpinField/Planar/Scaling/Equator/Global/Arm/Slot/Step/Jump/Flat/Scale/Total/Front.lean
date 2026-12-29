module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift
import Mathlib.Tactic.Linarith

/-! Compare the far part of a straight ray with a fixed range of
bends. Keep the signed correction for translating the hinge in the
same integral as the shifted reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

/-- A first moment over the enlarged pair, with a common terminal length. -/
def bend (S : Finset Sweep.Site → ℝ) (A b N t : ℝ) :=
  ∫ l in Ioo 0 N, l * (Pose.H S b (b*A) N t l - Pose.H S b (4*A) N t l)

/-- The correction for the movement of the small hinge. -/
def shift (S : Finset Sweep.Site → ℝ) (A b N t : ℝ) :=
  Shift.row (fun n l => Pose.H S b (b*A) n t l) A N

def far (S : Finset Sweep.Site → ℝ) (A b N : ℝ) :=
  ∫ l in Ioo (2*A) N, l * (Pose.H S b A N b l - Pose.H S b (2*A) N b l)

theorem length_le (ha : 0 < A) (hN : 4*A ≤ N * sin b)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) : 2*A ≤ N := by
  have hn := pos_of_mul_pos_left ((mul_pos (by norm_num : (0:ℝ) < 4) ha).trans_le hN)
    (acute_sine (Near.acute hb)).le
  linarith only [ha,hN,mul_le_mul_of_nonneg_left (sin_le_one b) hn.le]

theorem size (hs : SiteBound S M) {u v d : ℝ} (hu : 0 ≤ u)
    (b a N t : ℝ) (f : ℝ → ℝ) (hf : ∀ l, |f l| ≤ M) (h : v ≤ d) (hd : 0 ≤ d) :
    |∫ l in Ioo u v, l * (f l - Pose.H S b a N t l)| ≤ d * (M+M)*d := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := d*(M+M)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hu.trans_lt hl.1)]
    exact mul_le_mul (hl.2.le.trans h) ((abs_sub _ _).trans
      (add_le_add (hf l) (inside_bound hs (Pose.body b N t a) (Path.ray t l)))) (abs_nonneg _) hd
  have hm := (abs_nonneg _).trans (hf 0)
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioo]
  exact mul_le_mul_of_nonneg_left (max_le ((sub_le_self _ hu).trans h) hd)
    (mul_nonneg hd (add_nonneg hm hm))

theorem bend_bound (hs : SiteBound S M) (A b t : ℝ) (hn : 0 < N) :
    |bend S A b N t| ≤ N*(M+M)*N :=
  size hs le_rfl b (4*A) N t (Pose.H S b (b*A) N t)
    (fun _ => inside_bound hs _ _) le_rfl hn.le

theorem shift_bound (hs : SiteBound S M) (ha : 0 < A)
    (hn : 2*A ≤ N) {d : ℝ} (hd : N ≤ d) (b t : ℝ) :
    |shift S A b N t| ≤ d*(M+M)*d := by
  rw [shift,Shift.row,intervalIntegral.integral_of_le hn,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact size hs (mul_pos two_pos ha).le b (b*A) N t
    (fun l => Pose.H S b (b*A) (N+A/2) t (l+A/2)) (fun _ => inside_bound hs _ _) hd
    (((mul_pos two_pos ha).le.trans hn).trans hd)

private theorem shift_integrable (hs : SiteBound S M) (b A N t : ℝ) :
    IntegrableOn (fun l => Pose.H S b (b*A) (N+A/2) t (l+A/2)) (Ioo (2*A) N) := by
  have hp : Measurable (fun l : ℝ => (N+A/2,l+A/2)) :=
    measurable_const.prodMk (measurable_id'.add_const _)
  have hm := (Cap.measurable_H S b (b*A) t).comp hp
  refine Integrable.of_bound hm.aestronglyMeasurable M (.of_forall fun l => ?_)
  rw [Real.norm_eq_abs]
  exact inside_bound hs (Pose.body b (N+A/2) t (b*A)) (Path.ray t (l+A/2))

private theorem ordered (hs : StripEntropy S M) (ha : 0 < A)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (N t l : ℝ) :
    Pose.H S b (4*A) N t l ≤ Pose.H S b (b*A) N t l := by
  have hx : b*A ≤ 4*A := mul_le_mul_of_nonneg_right
    (by linarith only [hb.2]) ha.le
  have hm (r : ℝ) : MeasurableSet (Pose.body b N t r) :=
    (measurableSet_lt (measurable_const.sub (Complex.measurable_im.const_mul _))
      Complex.measurable_re).inter
      (((measurableSet_lt Complex.measurable_im measurable_const).union
        ((measurableSet_lt Complex.measurable_im (Complex.measurable_re.mul_const _)).inter
          (measurableSet_lt ((Complex.measurable_im.mul_const _).sub
            (Complex.measurable_re.mul_const _)) measurable_const))).inter
        (Complex.measurable_im (measurableSet_singleton (0:ℝ)).compl))
  exact inside_antitone hs.submod hs.site (hm _) (hm _)
    (fun _ h => ⟨lt_of_le_of_lt (sub_le_sub (neg_le_neg hx) le_rfl) h.1,h.2⟩) _

theorem compare (hs : StripEntropy S M) (ha : 0 < A)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (hN : 4*A ≤ N*sin b) :
    far S A b N ≤ bend S A b N t + shift S A b N t := by
  have hu := length_le ha hN hb
  have hp := (mul_pos two_pos ha).le
  have hi := Near.weight le_rfl ((Near.ray_integrable hs.site b (b*A) N t 0 N).sub
    (Near.ray_integrable hs.site b (4*A) N t 0 N))
  have hj := Near.weight hp ((shift_integrable hs.site b A N t).sub
    (Near.ray_integrable hs.site b (b*A) N t (2*A) N))
  have hx := setIntegral_mono_set hi (s := Ioo (2*A) N)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg hl.1.le (sub_nonneg.mpr (ordered hs ha hb N t l)))
    (.of_forall fun _ h => ⟨hp.trans_lt h.1,h.2⟩)
  rw [shift,Shift.row,intervalIntegral.integral_of_le hu,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine le_trans ?_ (add_le_add hx le_rfl)
  refine le_trans ?_ (integral_add (hi.mono_set (Ioo_subset_Ioo_left hp)) hj).le
  refine setIntegral_mono_on (Near.weight hp ((Near.ray_integrable hs.site b A N b (2*A) N).sub
    (Near.ray_integrable hs.site b (2*A) N b (2*A) N)))
      ((hi.mono_set (Ioo_subset_Ioo_left hp)).add hj) measurableSet_Ioo ?_
  intro l hl
  simp only [Pi.sub_apply]
  have h := (Pose.sandwich hs ha hb ht hN l).2
  linarith only [mul_le_mul_of_nonneg_left h (hp.trans hl.1.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
