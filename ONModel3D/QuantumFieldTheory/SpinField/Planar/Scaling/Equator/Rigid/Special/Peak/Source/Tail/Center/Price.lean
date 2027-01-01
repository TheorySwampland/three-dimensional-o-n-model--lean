module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The excess in the even prediction exponent is compatible with the
integrable power of the band increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

variable {K N U : ℕ} {A D : ℝ}

def rate (p A D : ℝ) := A*20000^p*(1+D)

def cost (p A D M J L P R : ℝ) := rate p A D * M * J * L * P * R^(-p)

namespace Chain

variable (h : Chain F f X Y z B M J L P p A D R C K N U)
include h

theorem price_nonneg : 0 ≤ Center.cost p A D M J L P R := by
  have hp := (prediction_nonneg ..).trans h.distant.price
  have ha := h.cost
  have hm := h.center.nonneg
  have hj := zero_lt_one.trans_le h.center.large
  have hl := zero_lt_one.trans_le h.center.unit
  have hd := h.price.pos
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) h.setting.radius
  unfold Center.cost rate
  positivity

theorem scale_le {a : ℝ} (hu : a ≤ (1+D)*L) :
    A * 20000^p * M * J * P * R^(-p) * a ≤ Center.cost p A D M J L P R := by
  have hp := (prediction_nonneg ..).trans h.distant.price
  have ha := h.cost
  have hm := h.center.nonneg
  have hj := zero_lt_one.trans_le h.center.large
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) h.setting.radius
  unfold Center.cost rate
  exact (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ A * 20000^p * M * J * P * R^(-p))).trans_eq (by ring)

theorem start (hr : C ≤ R) :
    |signal F f X Y z 1| ≤ Center.cost p A D M J L P R := by
  have he := (one_le_div (zero_lt_one.trans_le h.setting.pos)).mpr hr
  have hb := h.extend le_rfl he (h.center.basic
    ⟨h.setting.length,le_rfl,h.setting.smooth⟩)
  rw [one_rpow] at hb
  have hu : 1 ≤ (1+D)*L :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right h.price.pos.le) h.center.unit
  exact hb.trans ((le_of_eq (by ring)).trans (h.scale_le hu))

theorem step (hk : k ∈ Icc 1 (R/C)) (hw : w ∈ Icc k (2*k)) :
    |signal F f X Y z w - signal F f X Y z k| ≤ Center.cost p A D M J L P R*k^(-1/8:ℝ) := by
  rw [h.difference]
  have he : Window F k := ⟨h.setting.length,hk.1,h.setting.smooth⟩
  have hh := h.extend hk.1 hk.2 (h.center.product he hw h.price h.room)
  have hp := zero_lt_one.trans_le hk.1
  have hl := zero_lt_one.trans_le h.center.unit
  have hd := h.scale_le (a := D*L)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le)
  have hx := rpow_le_rpow_of_exponent_le hk.1
    (show p+(-5/4) ≤ (-1/8:ℝ) by linarith only [h.exponent.2])
  refine hh.trans (le_trans ?_ ((mul_le_mul_of_nonneg_right hd (by positivity :
    0 ≤ k^(p+(-5/4:ℝ)))).trans (mul_le_mul_of_nonneg_left hx h.price_nonneg)))
  rw [rpow_add hp]
  exact le_of_eq (by ring)

theorem price_total (hr : C ≤ R) :
    |signal F f X Y z (R/C)| ≤ total * Center.cost p A D M J L P R :=
  accumulate ((one_le_div (zero_lt_one.trans_le h.setting.pos)).mpr hr) h.price_nonneg
    (h.start hr) (fun _ hk _ hw _ => h.step hk hw)

end Chain

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
