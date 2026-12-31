module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common threshold for every input interval and a
common price for both advances, including the chart distortion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

variable {l δ C b d t₀ t₁ : ℝ}

structure Window (l δ c a d b r h : ℝ) : Prop where
  left : |c| ≤ 1/10
  right : |d| ≤ 1/10
  a_pos : 0 < a
  b_pos : 0 < b
  small : a+b+r ≤ 1/1000000
  short : 10000*(a+b+r) ≤ l
  margin : 0 < r
  width : 0 < h
  thin : 1600*h ≤ r
  depth : 16*h ≤ δ*r
  gap : a+b+1000000*r ≤ |c-d|

namespace Window

variable (g : Window l δ c a d b r h)
include g

theorem swap : Window l δ d b c a r h := by
  refine ⟨g.right,g.left,g.b_pos,g.a_pos,?_,?_,g.margin,g.width,g.thin,g.depth,?_⟩
  · rw [add_comm b a]; exact g.small
  · rw [add_comm b a]; exact g.short
  rw [add_comm b a,abs_sub_comm]
  exact g.gap

theorem band : Tight c (a+r) :=
  ⟨add_pos g.a_pos g.margin,by linarith only [g.left,g.small,g.b_pos]⟩

def radius (c a r h : ℝ) := span c (a+r) (2*h)

theorem bounds : radius c a r h ∈ Ioc (0:ℝ) (4*a+5*r) := by
  have hp := g.band.size (show 0 < 2*h by linarith only [g.width])
  exact ⟨hp.1,by unfold radius; linarith only [hp.2,g.thin,g.margin]⟩

theorem image : Scale (middle c (a+r)) (radius c a r h) r (16*h/r) (8*(2*h)) where
  center := g.band.projected
  radius := ⟨g.bounds.1,by linarith only [g.bounds.2,g.small,g.margin,g.a_pos,g.b_pos]⟩
  margin := ⟨g.margin,by linarith only [g.small,g.a_pos,g.b_pos]⟩
  tilt := ⟨div_pos (mul_pos (by norm_num) g.width) g.margin,
    (div_le_iff₀ g.margin).mpr (by linarith only [g.thin])⟩
  relation := by rw [div_mul_cancel₀ _ g.margin.ne']; ring

theorem separated : radius c a r h + radius d b r h + 20000*r ≤
    |middle c (a+r)-middle d (b+r)| :=
  (g.band.separated g.swap.band (by linarith only [g.gap,g.thin,g.margin])
    (by linarith only [g.margin] : 0 ≤ 20000*r) (by linarith only [g.width] : 0 < 2*h)).le

theorem compare (hC : 0 ≤ C) :
    cost C (radius c a r h) r (8*(2*h)) ≤ cost (2048*C) (a+b) r h := by
  have hr := g.margin
  have hh := g.width
  have ha := g.a_pos
  have hb := g.b_pos
  have he : (8*(2*h))^2 ≤ r := by
    have ht : r ≤ 1/1000000 := by linarith only [g.small,ha,hb]
    have hu : 8*(2*h) ≤ r := by linarith only [g.thin,hh]
    exact le_trans (pow_le_pow_left₀ (by positivity) hu 2)
      (by rw [sq]; exact mul_le_of_le_one_right hr.le (ht.trans (by norm_num)))
  have hp : 0 ≤ log (exp 1*r/(8*(2*h))^2) := log_nonneg ((one_le_div (by positivity)).mpr
    (he.trans (le_mul_of_one_le_left hr.le (one_le_exp_iff.mpr zero_le_one))))
  have hl : log (exp 1*r/(8*(2*h))^2) ≤ log (exp 1*r/h^2) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hh.le (by linarith only [hh]) 2))
  unfold cost
  refine mul_le_mul ?_ hl hp (by positivity)
  have hu : 256*(1+radius c a r h/r) ≤ 2048*(1+(a+b)/r) := by
    field_simp
    linarith only [g.bounds.2,hr,ha,hb]
  rw [show 8*(2*h)/r = 16*(h/r) by ring]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ C*(h/r)^2 by positivity)]

theorem priced {ξ : ℝ → H} {T : ℝ} (q : Lower.Source G τ ℱ)
    (v : Vacuum (ξ T)) (hp : Planes G (ξ T)) (hg : Corner.Rotations G ξ)
    (p : Long (ξ T) 𝓜 l δ C) (hC : 0 ≤ C) :
    let e := ENNReal.ofReal (cost (2048*C) (a+b) r h)
    Rate G (ξ T) c (a+r) d (b+r) (2*h) (e+e) := by
  intro e
  refine Rate.central q v hg g.band g.swap.band ?_
  have he := rate q v hp g.image p hC
    (by linarith only [g.short,g.bounds.2,g.a_pos,g.b_pos,g.margin])
    ((div_le_iff₀ g.margin).mpr g.depth)
    (by linarith only [g.short,g.a_pos,g.b_pos])
    g.swap.band.projected g.swap.image.radius.2 g.separated
  intro A B hA hB h₁ h₂
  have hu := ENNReal.ofReal_le_ofReal (g.compare hC)
  exact relax (he A B hA hB h₁ h₂) (add_le_add hu hu)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
