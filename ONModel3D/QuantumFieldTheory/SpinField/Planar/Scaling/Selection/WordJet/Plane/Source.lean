module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining a finite set of scalar choices preserves the original
quantifier order. Each slope can have its own threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset Filter PowerSeries Thread Real
open Meet.Sparse

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Trace (H s)} {B : ℕ}

/-- One polynomial in the slope for each record, with scalar
estimates along the nonnegative integer rays. -/
structure Rays (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (z : ∀ s, Trace (H s)) (B : ℕ) : Prop where
  regular : ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, Regular ((z s).rows x) (H s).length
  scalar : ∀ j : ℕ, Fixed.Source l a H (fun s => (z s).ray (j:ℝ)) B

theorem Rays.normalized (h : Rays l a H z B) :
    ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms,
      (mapChain (pack (a s)) ((z s).rows x)).Normalized (H s).length := by
  filter_upwards [h.regular, (h.scalar 0).normalized] with s hs ht x hx
  exact (hs x hx).pack_normalized (t := ((0:ℕ):ℝ)) (ht x hx) _

theorem quarter_absorb (ha : Meet.PositiveScale l a) (K : ℝ) :
    ∀ᶠ s in l, K * (√(√(a s)))⁻¹ ≤ (√(a s))⁻¹ := by
  have ht := ha.zero.sqrt.sqrt.const_mul K
  rw [sqrt_zero, sqrt_zero, mul_zero] at ht
  filter_upwards [ha.pos, ht.eventually_le_const zero_lt_one] with s hs he
  have hh := sqrt_pos.mpr (sqrt_pos.mpr hs)
  have h₁ := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hh).mpr he |>.trans_eq (one_div _)) (inv_nonneg.mpr hh.le)
  rwa [← mul_inv, mul_self_sqrt (sqrt_nonneg _)] at h₁

theorem Rays.rows (h : Rays l a H z B) (ha : Meet.PositiveScale l a) (m k d : ℕ) :
    ∀ᶠ s in l, Rows (H s).law.atoms (H s).law.q (fun x => mapChain (pack (a s)) ((z s).rows x))
      (testNorm k (a s)) (H s).length m (a s)⁻¹ d (√(a s))⁻¹ := by
  let K := (3:ℝ)^(d+1) * (m+1:ℝ)^(d+1)
  let C := interpolationCost m k ^ d * ((m+1:ℝ)^(d+1) * K)
  have hc := (eventually_all_finset (range (m+1))).mpr fun j _ =>
    (eventually_all_finset (range (m+1))).mpr fun i _ => (h.scalar j).coefficient i d
  filter_upwards [ha.pos, h.regular, hc, quarter_absorb ha C] with s hs hr hu hv
  have he (j : ℕ) (hj : j ∈ range (m+1)) :
      Rows (H s).law.atoms (H s).law.q
        (fun x => mapChain (sample (j:ℝ)) ((z s).rows x)) realNorm (H s).length m 1 d
        (K * (√(√(a s)))⁻¹) := by
    intro y hy
    exact Fixed.Axis.row_moment (v := (z s).ray (j:ℝ)) (fun l i hi => hu j hj i hi y hy l)
  intro y hy
  refine (rows_of_samples (H s).law.right hs hr he k y hy).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) hv

theorem Rays.loss (h : Rays l a H z B) (ha : Meet.PositiveScale l a) (m k A : ℕ) :
    ∀ᶠ s in l, ∀ i < (H s).length, ∑ x ∈ (H s).law.atoms, (H s).law.q x *
      radius (testNorm k (a s)) m (a s)⁻¹ ((mapChain (pack (a s)) ((z s).rows x)).defect i)
        ≤ a s^A := by
  have hc := (eventually_all_finset (range (m+1))).mpr fun j _ => (h.scalar j).loss ha m (A+1)
  have ht := ha.zero.const_mul (interpolationCost m k * (m+1:ℝ))
  rw [mul_zero] at ht
  filter_upwards [ha.pos, h.regular, hc, ht.eventually_le_const zero_lt_one] with s hs hr hu hv
  intro i hi
  refine (loss_of_samples (m := m) (M := a s^(A+1)) (H s).law.right hs hr hu k hi).trans ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hs.le _) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
