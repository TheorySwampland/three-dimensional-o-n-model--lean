module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the fixed geometric loss from the power of the sensor
radius in the local comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
open Final.Raw (reading)
variable {D U R E a : ℝ}

def loss (K A : ℝ) := 1+size K/A

def cost (K A C D : ℝ) :=
  C*D*(loss K A)^(1/8:ℝ)/A^3 * (loss K A)^(7/8:ℝ)

theorem loss_pos (hk : 1 ≤ K) (ha : 0 < A) : 0 < loss K A :=
  add_pos one_pos (div_pos (zero_lt_one.trans_le (size_large hk)) ha)

theorem cost_pos (hk : 1 ≤ K) (ha : 0 < A) (hc : 0 < C) (hd : 0 < D) :
    0 < cost K A C D := by
  have := loss_pos hk ha
  unfold cost
  positivity

namespace Bench

variable (e : Bench K t s u x) (ha : 0 < A)
include e ha

theorem toll (h : ℝ) :
    (Fixed.patch A t s u h x).loss (Gate.scale t s u x) ≤ (loss K A)^(1/8:ℝ) := by
  have hk := (inv_pos.mpr e.positive).trans_le e.scale.1
  have hv := zero_lt_one.trans_le e.speed.1
  change (1+Gate.scale t s u x/(A*(exp t*J s x u)))^(1/8:ℝ) ≤ _
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  exact add_le_add le_rfl (div_le_div₀
    (zero_le_one.trans (size_large e.high)) e.scale.2 ha (le_mul_of_one_le_right ha.le e.speed.1))

theorem factor (h : ℝ) :
    A^3 ≤ (Fixed.patch A t s u h x).factor :=
  pow_le_pow_left₀ ha.le (le_mul_of_one_le_right ha.le e.speed.1) 3

theorem aperture (hh : 0 < h) :
    (Fixed.patch A t s u h x).aperture ≤ loss K A * h := by
  change max (h*breadth t s x u/(A*(exp t * J s x u))) h ≤ _
  have hs := zero_lt_one.trans_le (size_large e.high)
  have hl : 1 ≤ loss K A := le_add_of_nonneg_right (by positivity)
  refine max_le ?_ (le_mul_of_one_le_left hh.le hl)
  rw [mul_comm (loss K A),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div₀ hs.le e.extent ha
    (le_mul_of_one_le_right ha.le e.speed.1)).trans
      (le_add_of_nonneg_left one_pos.le)) hh.le

end Bench

theorem price (e : Bench K t s u x) (ha : 0 < A) (hh : 0 < h)
    (hc : 0 < C) (hd : D ∈ Icc (0:ℝ) U) (he : 0 ≤ E) :
    let P := patch A t s u h x
    C*D*E*P.loss (Gate.scale t s u x)/P.factor * P.aperture^(7/8:ℝ) ≤
      cost K A C U * h^(7/8:ℝ) * E := by
  intro P
  have hU := hd.1.trans hd.2
  have hl := loss_pos e.high ha
  have hp : 0 ≤ P.aperture := hh.le.trans (le_max_right ..)
  have ht : 0 ≤ P.loss (Gate.scale t s u x) := by
    have hb := (inv_pos.mpr e.positive).trans_le e.scale.1
    have hv := zero_lt_one.trans_le e.speed.1
    change 0 ≤ (1+Gate.scale t s u x/(A*(exp t*J s x u)))^(1/8:ℝ)
    positivity
  refine le_trans (mul_le_mul
    (div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.2 hc.le) he)
        (e.toll ha h) ht (by positivity)) (pow_pos ha 3) (e.factor ha h))
    (rpow_le_rpow hp (e.aperture ha hh) (by norm_num : (0:ℝ) ≤ 7/8))
    (by positivity) (by positivity)) ?_
  rw [Real.mul_rpow hl.le hh.le]
  unfold cost
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
