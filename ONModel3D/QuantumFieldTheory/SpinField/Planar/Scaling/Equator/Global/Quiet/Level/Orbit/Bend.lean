module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximate a straight shoulder from inside by tangent disks.
The normal length grows while the tangency point stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Metric Set Real
open Strong.Edge (coord locate coord_locate coord_sq band side)

structure Bend (s a b R : ℝ) : Prop where
  pos : 0 < s
  slope : |a| ≤ 1/100
  offset : |b| ≤ s/4
  large : 1000*s ≤ R

namespace Bend

variable {s e a b R : ℝ} {c z w : ℂ} {u : Circle} {N : Set ℂ}

def center (c : ℂ) (u : Circle) (a b R : ℝ) := locate c u ⟨a*R,b-R⟩

def radius (a R : ℝ) := √((a*R)^2 + R^2)

def region (c : ℂ) (u : Circle) (a b R : ℝ) :=
  ball (center c u a b R) (radius a R)

theorem large_radius (a R : ℝ) : R ≤ radius a R := by
  refine le_trans (le_abs_self R) ?_
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem equation (c : ℂ) (u : Circle) (a b R : ℝ) (z : ℂ) :
    let p := coord c u z
    dist z (center c u a b R)^2 - radius a R ^ 2 =
      p.re^2 + (p.im-b)^2 - 2*R*(a*p.re+b-p.im) := by
  dsimp only
  rw [center,← Strong.Edge.dist_coord c u,coord_locate,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,radius,sq_sqrt (by positivity)]
  ring

theorem membership (hr : 0 < R) :
    z ∈ region c u a b R ↔
      (coord c u z).re^2 + ((coord c u z).im-b)^2 < 2*R*(a*(coord c u z).re+b-(coord c u z).im) := by
  rw [region,mem_ball,← sq_lt_sq₀ dist_nonneg (hr.le.trans (large_radius a R)),
    ← sub_neg, equation,sub_neg]

theorem below (hr : 0 < R) (hz : z ∈ region c u a b R) :
    (coord c u z).im < a*(coord c u z).re+b :=
  sub_pos.mp (pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) (membership hr |>.mp hz))
    (by positivity))

variable (h : Bend s a b R) (he : |e| = 1)
include h

theorem length : 0 < R := by linarith only [h.pos,h.large]

include he

theorem height (hz : z ∈ band c u s e) : |a*(coord c u z).re + b| ≤ s/2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hh := mul_le_mul h.slope (Pivot.Collar.bounds he hz).1 (abs_nonneg _) (by norm_num)
  linarith only [hh,h.offset,h.pos]

theorem lower (hz : z ∈ band c u s e) (hy : (coord c u z).im ≤ -s) :
    z ∈ region c u a b R := by
  apply (membership h.length).mpr
  have hi : |(coord c u z).im-b| ≤ 4*s := (abs_sub _ _).trans
    (by linarith only [hz.2,h.offset,h.pos])
  have hx := pow_le_pow_left₀ (abs_nonneg _) (Pivot.Collar.bounds he hz).1 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hx hy'
  have hh : s/2 ≤ a*(coord c u z).re + b - (coord c u z).im := by
    linarith only [(abs_le.mp (h.height he hz)).1,hy]
  have hu := mul_le_mul h.large hh (half_pos h.pos).le h.length.le
  linarith only [hx,hy',hu,sq_pos_of_pos h.pos]

theorem across : side c u s e (center c u a b R) (radius a R) (2*s) := by
  constructor
  · intro z hz hy
    exact (mem_ball.mp (h.lower he hz (by linarith only [hy,h.pos]))).le
  intro z hz hy
  exact le_of_not_gt fun hh => by
    have hm := below h.length (show z ∈ region c u a b R from mem_ball.mpr hh)
    linarith only [hm,hy,(abs_le.mp (h.height he hz)).2,h.pos]

theorem slope_bound (hz : z ∈ band c u s e) (hz' : dist z (center c u a b R) = radius a R)
    (hw : w ∈ band c u s e) (hw' : dist w (center c u a b R) = radius a R) :
    |(coord c u z).im-(coord c u w).im| ≤ |(coord c u z).re-(coord c u w).re| := by
  let X := coord c u z
  let Y := coord c u w
  have h₁ := equation c u a b R z
  have h₂ := equation c u a b R w
  rw [hz'] at h₁
  rw [hw'] at h₂
  have hi : (X.im-Y.im)*(2*R+X.im+Y.im-2*b) = (X.re-Y.re)*(2*a*R-X.re-Y.re) := by
    unfold X Y
    linarith only [h₁,h₂]
  have hl : R ≤ |2*R+X.im+Y.im-2*b| := by
    refine le_trans ?_ (le_abs_self _)
    unfold X Y
    linarith only [h.large,h.pos,(abs_le.mp hz.2).1,(abs_le.mp hw.2).1,(abs_le.mp h.offset).2]
  have hu : |2*a*R-X.re-Y.re| ≤ R := by
    obtain ⟨hn,hp⟩ := abs_le.mp h.slope
    obtain ⟨hxl,hxu⟩ := abs_le.mp (Pivot.Collar.bounds he hz).1
    obtain ⟨hyl,hyu⟩ := abs_le.mp (Pivot.Collar.bounds he hw).1
    unfold X Y
    apply abs_le.mpr
    constructor <;> linarith only [hxl,hxu,hyl,hyu,h.large,h.pos,
      mul_le_mul_of_nonneg_right hn h.length.le,mul_le_mul_of_nonneg_right hp h.length.le]
  apply le_of_mul_le_mul_right _ h.length
  refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
  rw [← abs_mul,hi,abs_mul]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

theorem round (hr : ∀ z ∈ band c u s e, z ∈ N ↔ z ∈ region c u a b R) :
    Nonempty (Strong.Edge.Shoulder N c u s e) :=
  ⟨center c u a b R,radius a R,(by linarith only [h.pos,h.large,large_radius a R]),
    .inl (Set.ext fun z => and_congr_left (hr z)),.inl (h.across he),
    fun _ hz hz' _ hw hw' => h.slope_bound he hz hz' hw hw'⟩

end Bend
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
