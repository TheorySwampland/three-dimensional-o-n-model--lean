module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform estimates for the two forms of the supporting equations, away from and near a contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace

variable {a h j r s t u v y ξ η τ ε b : ℝ} {x : Space}
    {p f m : ℝ → ℝ}

theorem regular_score (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (hh : Regular a x)
    (he : η ≤ 1/10^100) (h : Tight (η * errorSize a x) f) :
    Tight (scale a x) f := by
  have h₀ : 0 ≤ errorSize a x := add_nonneg
    (add_nonneg (abs_nonneg _) (mul_nonneg ha.1.le (abs_nonneg _))) (sq_nonneg _)
  have hb : η * errorSize a x ≤ scale a x := by
    unfold scale
    linarith only [error_bound ha hx hh,mul_le_mul_of_nonneg_right he h₀,size_nonneg a x]
  refine ⟨fun _ hr => (h.1 _ hr).trans hb,fun r hr s hs => ?_⟩
  exact (h.2 r hr s hs).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

def localError (a j : ℝ) (x : Space) (p f m : ℝ → ℝ) (r : ℝ) :=
  (f r - p r) * gap a x + m r * (x 1 - j)

theorem tilt_score (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (hj : |j| = a)
    (hm : j*x 1 ≥ 0) (he : ε ≤ 1/10^100)
    (ht : Tight (ε*a) (fun r => f r - p r)) (hk : Tight (ε*a) m) :
    Tight (scale a x) (localError a j x p f m) := by
  have h₀ : a * |gap a x| ≤ size a x := (mul_le_of_le_one_left
    (abs_nonneg _) ha.2).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hh : ε*a*(|gap a x|+|x 1-j|) ≤ scale a x := by
    unfold scale
    have hh := mul_le_mul_of_nonneg_right he (mul_nonneg ha.1.le
      (add_nonneg (abs_nonneg (gap a x)) (abs_nonneg (x 1-j))))
    linarith only [hh,h₀,one_side ha hx hj hm,size_nonneg a x]
  have aux (b c d : ℝ) (hd : 0 ≤ d) (hb : |b| ≤ ε*a*d) (hc : |c| ≤ ε*a*d) :
      |b * gap a x + c * (x 1 - j)| ≤ scale a x * d := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (gap a x)),
      mul_le_mul_of_nonneg_right hc (abs_nonneg (x 1-j)),mul_le_mul_of_nonneg_right hh hd]
  constructor
  · intro r hr
    simpa only [mul_one,localError] using aux _ _ 1 zero_le_one
      ((ht.1 _ hr).trans_eq (mul_one _).symm) ((hk.1 _ hr).trans_eq (mul_one _).symm)
  intro r hr s hs
  have h₁ := ht.2 r hr s hs
  have h₂ := hk.2 r hr s hs
  rw [Real.dist_eq] at h₁ h₂
  rw [Real.dist_eq,localError,localError,add_sub_add_comm,← sub_mul,← sub_mul]
  exact aux _ _ _ (abs_nonneg _) h₁ h₂

theorem local_mem (a j : ℝ) (x : Space) (p f m : ℝ → ℝ) (r : ℝ) :
    Stack.Portal.above a (f r) (m r) j x ↔
      p r * gap a x + localError a j x p f m r < x 2 := by
  unfold localError gap Stack.Portal.above
  exact iff_of_eq (congrArg (fun y => y < x 2) (by ring))

structure Falling (p : ℝ → ℝ) : Prop where
  range : ∀ r ∈ widths, p r ∈ slopeRange
  fall : ∀ r ∈ widths, ∀ s ∈ widths, r < s → (s-r)/10000 ≤ p r-p s

theorem low (h : Tight (scale a x) f) (hr : r ∈ widths)
    (he : t*gap a x + f r < x 2) : Low a t x := by
  unfold Low
  linarith only [he,(abs_le.mp (h.1 r hr)).1]

theorem high (h : Tight (scale a x) f) (hr : r ∈ widths)
    (he : ¬t*gap a x + f r < x 2) : High a t x := by
  unfold High
  linarith only [he,(abs_le.mp (h.1 r hr)).2]

theorem decrease (hp : Falling p) (h : Tight (scale a x) f)
    (hr : r ∈ widths) (hs : s ∈ widths) (hlt : r < s) (hd : 0 < gap a x)
    (hy : |x 2| ≤ 4*|gap a x|) :
    p s*gap a x + f s + (s-r)*gap a x/20000 ≤ p r*gap a x + f r := by
  have h₁ := h.2 s hs r hr
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hlt)] at h₁
  have h₂ : scale a x ≤ gap a x/10^6 := by
    rw [abs_of_pos hd] at hy
    rw [scale,size,abs_of_pos hd]
    linarith only [hd,hy]
  linarith only [(abs_le.mp h₁).2,mul_le_mul_of_nonneg_right
    (hp.fall _ hr _ hs hlt) hd.le,mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hlt).le,
    mul_pos (sub_pos.mpr hlt) hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
