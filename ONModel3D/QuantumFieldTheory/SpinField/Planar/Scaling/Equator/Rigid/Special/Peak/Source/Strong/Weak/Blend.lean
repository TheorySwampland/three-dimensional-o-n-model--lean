module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Trade half of the contact gain for a positive power of the source. This absorbs every logarithmic coefficient introduced by changing the endpoint lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem blend (hη : η ∈ Ioc (0:ℝ) 1) (hB : 1 ≤ B) (hJ : 0 < J)
    (hT : T ∈ Ioc (0:ℝ) 1) {r Y : ℝ} (hr : 0 < r)
    (hf : |Y| ≤ 2*B*shape η r) (hc : |Y| ≤ J*T/r^8 + J*T) :
    |Y| ≤ (2*B+2*J)*T^(η/16)*shape (η/2) r := by
  let q := η/16
  have hq : q ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hη.1 (by norm_num),by unfold q; linarith only [hη.2]⟩
  have ht := hT.1
  by_cases hi : 1 ≤ r
  · have h₀ : T ≤ T^q := power_le hq.2 ⟨ht.le,hT.2⟩
    have hh := shape_ge (η/2) r
    refine hc.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hh))
    linarith only [div_le_self (by positivity : 0 ≤ J*T) (one_le_pow₀ hi (n := 8)),
      mul_le_mul_of_nonneg_left h₀ hJ.le,show 0 ≤ B*T^q by positivity,
      show q = η/16 from rfl]
  have h' := le_of_not_ge hi
  have hm : |Y| ≤ (2*B+2*J)*shape η r*(T/r^8)^q := by
    by_cases hu : 1 ≤ T/r^8
    · have hs := shape_ge η r
      refine hf.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (one_le_rpow hu hq.1.le)))
      exact mul_le_mul_of_nonneg_right (by linarith only [hJ]) (zero_le_one.trans hs)
    have hd : T/r^8 ≤ (T/r^8)^q := power_le hq.2 ⟨by positivity,le_of_not_ge hu⟩
    have he := pow_le_one₀ hr.le h' (n := 8)
    have hh : T ≤ T/r^8 := (le_div_iff₀ (pow_pos hr 8)).mpr
      (mul_le_of_le_one_right ht.le he)
    have hs := le_mul_of_one_le_right (by positivity : 0 ≤ 2*B+2*J) (shape_ge η r)
    refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (T/r^8)^q)))
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hd hJ.le,
      mul_le_mul_of_nonneg_left hh hJ.le,show 0 ≤ B*(T/r^8)^q by positivity]
  refine hm.trans_eq ?_
  rw [shape_small hη.2 ⟨hr,h'⟩,shape_small (by linarith only [hη.2] : η/2 ≤ 1) ⟨hr,h'⟩,
    div_rpow ht.le (pow_nonneg hr.le 8),← rpow_natCast_mul hr.le,div_eq_mul_inv,
    ← rpow_neg hr.le]
  have he : r^(η-5)*r^(-((8:ℕ):ℝ)*q) = r^(η/2-5) := by
    rw [← rpow_add hr]
    unfold q
    norm_num
    congr 1
    ring
  rw [neg_mul] at he
  rw [← he]
  unfold q
  ring

def loss (d η T : ℝ) := (|-(log T/d)|^2+|-(log T/d)|)*T^(η/16)

theorem loss_limit (d : ℝ) (hη : 0 < η) : Tendsto (loss d η) (𝓝[>] 0) (𝓝 0) := by
  have h₀ := (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < η/16)).div_const d
  have h₁ := (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < η/32)).div_const d
  have he := (h₁.abs.pow 2).add h₀.abs
  rw [zero_div,abs_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [loss,abs_neg,← div_mul_eq_mul_div,← div_mul_eq_mul_div,abs_mul,abs_mul,
    abs_of_pos (rpow_pos_of_pos hp (η/32)),abs_of_pos (rpow_pos_of_pos hp (η/16)),
    mul_pow,← rpow_mul_natCast hp.le,show η/32*((2:ℕ):ℝ) = η/16 by norm_num; ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
