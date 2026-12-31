module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Average
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Leak
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Gain
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Selection

/-! A single finite-volume step of the two simultaneous decay estimates.
The available volume bound is expressed in the ambient length x, while
the separation scale l may be smaller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)

variable {x l a : ℝ}

structure Scale (x l r a D : ℝ) : Prop where
  length : 2 ≤ l
  radius : 1 ≤ r
  upper : r ≤ x
  small : r^2 ≤ a*l/64
  noise : 8 * size x ≤ Real.exp (r/2)
  cut : Cylinder.Cuts.constant ≤ a^2 * r^31
  cost : 2*coefficient D ≤ x
  gain : (4*D)^2/(a/64)^3 ≤ r

structure Room (L b d : ℕ+) (x l : ℝ) : Prop where
  first : l ≤ L.val
  second : l ≤ b.val
  third : l ≤ d.val
  volume : (Fintype.card (Torus L b d) : ℝ) ≤ size x

abbrev At (L b d : ℕ+) (E : Axes N) (β h l t X : ℝ) :=
  Envelope (net L b d β) (High.field N L b d h) E h l t X

theorem start (w : Room L b d x l) (e : Rotated E k) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (β t r : ℝ) : At L b d E β h l t (price x r 0) := by
  rw [price,pow_zero,div_one]
  exact initial (High.J_symm _ _) (e.probe hh hh' w.volume) le_rfl _

set_option maxHeartbeats 700000 in
theorem pass (w : Room L b d x l) (e : Rotated E k) (hN : 2 ≤ N.val)
    (hβ : 0 ≤ β) (hh : 0 < h) (hh' : h ≤ 1) (hf : r^100 ≤ h*l^2)
    (ha : 0 < a) (ha' : a ≤ 1/8) (s : Scale x l r a (6*β+1))
    {m : ℕ} (hw : Damped N L b d β h r (1/x^(m+20)))
    (prev : At L b d E β h l ((a/64)*l) (price x r m)) :
    At L b d E β h l (a*l) (price x r (m+1)) := by
  have hl : 0 < l := zero_lt_two.trans_le s.length
  have hr : 0 < r := zero_lt_one.trans_le s.radius
  have hx : 0 < x := hr.trans_le s.upper
  have hv : 0 < a/64*l := by positivity
  have ht : a*l ≤ l/8 := by linarith only [mul_le_mul_of_nonneg_right ha' hl.le]
  have hu : a/64*l ≤ l/8 := by linarith only [ht,hl]
  have hv' : 2*(a/64*l) ≤ l := by linarith only [hu,hl]
  have hsep : 4*(a/64*l)+r+2 ≤ a*l/8 := by
    have hr₂ := mul_le_mul_of_nonneg_right s.radius hr.le
    linarith only [hr₂,s.small,s.radius]
  have hcut : SectionAt L b d l (a*l) r :=
    local_section ha s.length ht s.radius (by linarith only [s.small,mul_pos ha hl])
      ((mul_le_mul_of_nonneg_left w.volume (by norm_num : (0:ℝ) ≤ 8)).trans s.noise) s.cut
  have hp := hw.input e hβ hh.le hh' w.volume (by positivity)
  have hX : 0 < price x r m := by unfold price size; positivity
  have hs := e.average hN hβ hh hv hu (hv'.trans w.first) (hv'.trans w.second)
    (hv'.trans w.third) prev
  have hb := update_price m hl (show 0 < a/64 by positivity) hh s.radius s.upper s.cost s.gain hf
  exact hp.advance (e.probe hh.le hh' w.volume) w.volume (by unfold size; positivity)
    hcut s.radius (by linarith only [mul_pos ha hl]) (by positivity) hsep hX.le prev
    (by positivity) hs hb

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
