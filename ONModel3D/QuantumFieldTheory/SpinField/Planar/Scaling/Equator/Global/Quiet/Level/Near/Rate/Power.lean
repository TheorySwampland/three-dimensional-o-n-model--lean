module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform power bounds over a common filter. The running scale
is independent of latitude, so the final majorant can be used on
the full interval at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Filter Real
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m f g : ι → ℝ} {a b c : ℝ}

def Order (l : Filter ι) (m : ι → ℝ) (a : ℝ) (f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, 1 ≤ m i ∧ |f i| ≤ C * m i ^ a

theorem radius (hm : Tendsto m l atTop) (a : ℝ) : Order l m a (fun i => m i ^ a) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hm.eventually_ge_atTop 1] with i hi
  have h := zero_lt_one.trans_le hi
  exact ⟨hi,by rw [one_mul,abs_of_nonneg (by positivity)]⟩

theorem const (hm : Tendsto m l atTop) (x : ℝ) : Order l m 0 (fun _ => x) := by
  refine ⟨|x|+1,by positivity,?_⟩
  filter_upwards [hm.eventually_ge_atTop 1] with i hi
  exact ⟨hi,by rw [rpow_zero,mul_one]; exact le_add_of_nonneg_right zero_le_one⟩

theorem Order.raise (hf : Order l m a f) (ha : a ≤ b) : Order l m b f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hi.1 ha) hC.le)⟩

theorem Order.add (hf : Order l m a f) (hg : Order l m a g) :
    Order l m a (fun i => f i + g i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,k] with i hi ki
  exact ⟨hi.1,(abs_add_le _ _).trans ((add_le_add hi.2 ki.2).trans_eq (add_mul ..).symm)⟩

theorem Order.mul (hf : Order l m a f) (hg : Order l m b g) :
    Order l m (a+b) (fun i => f i * g i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,k] with i hi ki
  have hp := zero_lt_one.trans_le hi.1
  refine ⟨hi.1,?_⟩
  rw [abs_mul,rpow_add hp,mul_mul_mul_comm]
  exact mul_le_mul hi.2 ki.2 (abs_nonneg _) (by positivity)

theorem Order.left (hf : Order l m a f) (x : ℝ) : Order l m a (fun i => x * f i) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(|x|+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi
  refine ⟨hi.1,?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hi.2 (abs_nonneg _) (by positivity)

theorem Order.right (hf : Order l m a f) (x : ℝ) : Order l m a (fun i => f i * x) := by
  simpa only [mul_comm x] using hf.left x

theorem Order.pow (hf : Order l m a f) (n : ℕ) : Order l m (a*n) (fun i => f i ^ n) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C^n,by positivity,?_⟩
  filter_upwards [h] with i hi
  refine ⟨hi.1,?_⟩
  rw [abs_pow,rpow_mul_natCast (zero_le_one.trans hi.1),← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi.2 _

theorem Order.rpow (hf : Order l m a f) (hb : 0 ≤ b) (hp : ∀ᶠ i in l, 0 ≤ f i) :
    Order l m (a*b) (fun i => f i ^ b) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C^b,by positivity,?_⟩
  filter_upwards [h,hp] with i hi hpi
  have hmi := zero_le_one.trans hi.1
  refine ⟨hi.1,?_⟩
  rw [abs_of_nonneg (rpow_nonneg hpi _),rpow_mul hmi,← mul_rpow hC.le (rpow_nonneg hmi _)]
  exact rpow_le_rpow hpi ((le_abs_self _).trans hi.2) hb

theorem Order.div_radius (hf : Order l m a f) (b : ℝ) :
    Order l m (a-b) (fun i => f i / m i ^ b) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  have hp := zero_lt_one.trans_le hi.1
  refine ⟨hi.1,?_⟩
  rw [abs_div,abs_of_pos (rpow_pos_of_pos hp _),rpow_sub hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi.2 (by positivity)

theorem Order.div_square (hf : Order l m a f) (b : ℝ) :
    Order l m (a-b*2) (fun i => f i / (m i ^ b)^2) := by
  obtain ⟨C,hC,h⟩ := hf.div_radius (b*2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  rw [← rpow_mul_natCast (zero_le_one.trans hi.1)]
  norm_num
  exact hi

theorem Order.mono (hf : Order l m a f) (h : ∀ᶠ i in l, |g i| ≤ |f i|) : Order l m a g := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,h] with i hi hh using ⟨hi.1,hh.trans hi.2⟩

theorem Order.small (hf : Order l m a f) (hm : Tendsto m l atTop) (ha : a < 0) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨C,hC,hf⟩ := hf
  have ht := ((tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hm).const_mul C
  rw [neg_neg,mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hf.mono fun _ h => h.2) ht

theorem Order.below (hf : Order l m a f) (hm : Tendsto m l atTop) (hab : a < b)
    (hc : 0 < c) : ∀ᶠ i in l, f i < c * m i ^ b := by
  filter_upwards [((hf.div_radius b).small hm (sub_neg.mpr hab)).eventually_lt_const hc,
    hm.eventually_gt_atTop 0] with i hi hp
  exact (div_lt_iff₀ (rpow_pos_of_pos hp _)).mp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
