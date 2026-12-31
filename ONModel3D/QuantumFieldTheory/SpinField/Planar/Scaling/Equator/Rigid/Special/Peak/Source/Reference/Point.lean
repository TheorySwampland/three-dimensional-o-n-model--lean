module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Size
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a distant integration cell the scalar supplies its cubic
price and the reference word supplies one additional power.
Splitting off a quarter power leaves an integrable bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Source.Lattice (siteAt)
open Equator.Quiet.Profile (Primitive)

def decay (x : Point 2) := (1 + ‖x‖)^(-(13/4:ℝ))

def cost (C s : ℝ) := C * (2 * spread s) * (64:ℝ)^(7/2:ℝ)

theorem decay_integrable : Integrable decay :=
  integrable_one_add_norm (by norm_num [Point] : (Module.finrank ℝ (Point 2) : ℝ) < 13/4)

theorem decay_nonneg (x : Point 2) : 0 ≤ decay x := by unfold decay; positivity

variable {s R L C r P a c M u v q : ℝ} {k N : ℕ} {F : Frame} {x : Point 2}

theorem cost_pos (hC : 0 < C) (s : ℝ) : 0 < cost C s := by
  have := spread_pos s
  unfold cost
  positivity

theorem split (hR : 0 < R) (hx : R ≤ 64 * size x) :
    size x ^ (-(7/2:ℝ)) ≤ (64:ℝ)^(7/2:ℝ) * R^(-(1/4:ℝ)) * decay x := by
  have hp : 0 < size x := by unfold size; positivity
  have hu : R / 64 ≤ size x := by linarith only [hx]
  rw [show -(7/2:ℝ) = -(1/4:ℝ) + -(13/4:ℝ) by norm_num, Real.rpow_add hp]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hu
    (by norm_num)) (by positivity : 0 ≤ size x ^ (-(13/4:ℝ)))).trans_eq ?_
  rw [size, decay, Real.div_rpow hR.le (by norm_num),
    Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (64:ℝ)),
    Real.rpow_neg (by norm_num : 0 ≤ (64:ℝ)), div_inv_eq_mul, div_inv_eq_mul]
  rw [show (7/2:ℝ) = 1/4+13/4 by norm_num, Real.rpow_add (by norm_num : 0 < (64:ℝ))]
  ring

theorem combine {w : ℝ} (hs : 1 ≤ size x) (hR : 0 < R) (hx : R ≤ 64 * size x)
    (_hw : 0 ≤ w) (hw' : w ≤ 2 * spread s / size x)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hC : 0 < C) (hP : 0 ≤ P) (ha : 0 < a) :
    C * w * (P * a * (size x ^ 3)⁻¹ * max (size x ^ r) (size x ^ (-r))) ≤
      cost C s * P * a * R^(-(1/4:ℝ)) * decay x := by
  have hp := zero_lt_one.trans_le hs
  have hm : max (size x ^ r) (size x ^ (-r)) ≤ size x ^ (1/2:ℝ) :=
    max_le (Real.rpow_le_rpow_of_exponent_le hs hr.2)
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hr.1]))
  have h₁ := mul_le_mul_of_nonneg_left hw' hC.le
  have h₂ := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ P * a * (size x ^ 3)⁻¹)
  have he : 0 ≤ max (size x ^ r) (size x ^ (-r)) := le_max_of_le_left (by positivity)
  refine (mul_le_mul h₁ h₂ (by positivity) (by have := spread_pos s; positivity)).trans ?_
  have hg : size x ^ (-(7/2:ℝ)) = (size x ^ 4)⁻¹ * size x ^ (1/2:ℝ) := by
    rw [show -(7/2:ℝ) = -(↑(4:ℕ):ℝ) + 1/2 by norm_num, Real.rpow_add hp,
      Real.rpow_neg hp.le, Real.rpow_natCast]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (split hR hx)
    (by have := spread_pos s; positivity : 0 ≤ C * (2*spread s) * P * a)).trans_eq
      (by unfold cost; ring))
  rw [hg]
  exact le_of_eq (by field_simp)

theorem point (hC : 0 < C) (hk : 0 < k) (hN : 64 ≤ N) (hq : 1 < q)
    (h : Remote F.ν k N q C) (ht : threshold N s ≤ F.t)
    (hR : minimum k s ≤ R) (hL : R ≤ L) (hu : L ≤ exp (c*M))
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hP : 0 ≤ P) (ha : 0 < a)
    (hf : Primitive F.ν F.V (exp F.t) M c P r a F.A)
    (hv : |v| ≤ 1)
    (hx : cut L (F.position (siteAt F x)) ≠ cut R (F.position (siteAt F x))) :
    |F.traceTerm (F.tracePoint s v) (siteAt F x)| ≤
      cost C s * P * a * R^(-(1/4:ℝ)) * decay x := by
  have ht' : 0 ≤ F.t := (le_max_left ..).trans ht
  obtain ⟨h₁, h₂, h₃⟩ := separated ht' hR hL hx
  obtain ⟨hn, hw⟩ := width_bound hN ht hv
  obtain ⟨hb, hw', hd⟩ := ratio hk ht' hw hR h₁
  have hp : size x ∈ Icc (exp (-(c*M))) (exp (c*M)) := by
    have h₀ := hb.trans (h₂.trans hu)
    exact ⟨(exp_le_one_iff.mpr (neg_nonpos.mpr (one_le_exp_iff.mp h₀))).trans hb,
      h₂.trans hu⟩
  have hs := Nat.floor_mono (half_le_self (mul_pos (zero_lt_one.trans_le hb) (exp_pos F.t)).le)
  refine (h rfl hn hw' hs hf.scalar (hf.reading _ hp) _ h₃).trans ?_
  have hw₀ : 0 < Equator.Quiet.Profile.width (F.t+s-v) := by omega
  have hw₁ : (Equator.Quiet.Profile.width (F.t+s-v):ℝ) / ⌊size x * exp F.t⌋₊ ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr ((Nat.mul_pos hk hw₀).trans_le hw'))).mpr
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ hk).trans hw'))
  have hw₂ := Real.rpow_le_rpow_of_exponent_ge (div_pos
    (Nat.cast_pos.mpr hw₀) (Nat.cast_pos.mpr ((Nat.mul_pos hk hw₀).trans_le hw')))
    hw₁ hq.le
  rw [Real.rpow_one] at hw₂
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hw₂ hC.le) (hf.price _ hp)
    (prediction_nonneg ..) (by positivity)).trans
      (combine hb ((minimum_pos k s).trans_le hR) h₁ (by positivity) hd hr hC hP ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
