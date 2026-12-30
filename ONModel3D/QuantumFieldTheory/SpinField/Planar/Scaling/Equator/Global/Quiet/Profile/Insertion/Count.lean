module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Magnetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the hole radius by a factor of at most two. The count
is computed from the physical lattice flux. The same count removes
the leading spin in either order of the two sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Selection.Observation.Estimate.Single (spin)
open Rigid.Special.WallFilter (Reading Polar)

structure Rate (ν : State) where
  E : Count.Estimate ν
  β : ℝ
  K : ℝ
  power : β ∈ Ioo (1/2:ℝ) (3/4)
  positive : 0 < K
  magnetic : ∀ t ≥ (0:ℝ), ∀ v ∈ Ioc (0:ℝ) 1, 1 ≤ v*exp t →
    leg ν ⌊v*exp t⌋₊ ≤ K * amp ν t * v^(-β)

variable {ν : State} {u w t r C a x y : ℝ}

theorem rate (hν : IsFreeBoundaryState betaChi ν) : Nonempty (Rate ν) := by
  obtain ⟨E⟩ := Count.estimate hν
  obtain ⟨β,hβ,K,hK,h⟩ := Count.outer_leg hν
  exact ⟨⟨E,β,K,hβ,hK,h⟩⟩

namespace Rate

variable (T : Rate ν)

def trace (C : ℝ) := T.E.B * Count.volumeCost * 64^4 * C

def noise (C : ℝ) := T.E.B * Count.volumeCost * 32 * C

def price (C a r u w x : ℝ) :=
  T.K * T.trace C * 128^T.E.α * a * u^(-r) * w^(-T.β) * (u/w)^T.E.α +
    T.K * T.E.B * T.noise C * exp (-(x/4))

theorem noise_bound (hw : w ∈ Ioc (0:ℝ) 1) (hx : exp (-x) ≤ w) :
    exp (-x) * w^(-T.β) ≤ exp (-(x/4)) := by
  have h₀ := neg_nonpos.mp (exp_le_one_iff.mp (hx.trans hw.2))
  have hp := lt_trans (by norm_num : (0:ℝ) < 1/2) T.power.1
  have h := rpow_le_rpow_of_nonpos (exp_pos _) hx
    (by linarith only [hp] : -T.β ≤ 0)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp,← exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right T.power.2.le h₀])

private theorem transfer_price (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 < u) (ht : 0 ≤ t)
    (hw : w ∈ Ioc (0:ℝ) 1) (hlarge : 1 ≤ w*exp t) (hx : exp (-x) ≤ w)
    (hg : y ≤ 128^T.E.α * (u/w)^T.E.α) :
    (T.E.B * (Count.volumeCost * (64^4*C*a*u^(-r))) * y +
      T.E.B * (T.E.B * (Count.volumeCost * 32 * (C*exp (-x))))) * leg ν ⌊w*exp t⌋₊ ≤
      T.price C a r u w x * amp ν t := by
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := T.positive
  have h₄ := hw.1
  have h₅ := amp_pos ν t
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl)
    (T.magnetic _ ht _ hw hlarge) (leg_pos T.E.test.free _).le (by positivity)).trans ?_
  have hε := mul_le_mul_of_nonneg_left (T.noise_bound hw hx)
    (show 0 ≤ T.K * T.E.B * T.noise C * amp ν t by unfold noise; positivity)
  unfold price trace noise
  unfold noise at hε
  linarith only [hε]

end Rate

namespace Frame

variable (F : Frame)

def annular (u v : ℝ) := Count.layer (Count.inner (exp F.t) u) (F.clip v - F.clip u) F.A

def reversed (u v : ℝ) := Count.opposite (Count.inner (exp F.t) u) (F.clip v - F.clip u) F.A

theorem correction_sub (u v : ℝ) (z : Site) (ω : QFTInfra.Foundation.Point 2 → ℝ) :
    F.correction u z ω - F.correction v z ω = F.count u - F.count v := by
  rw [correction,correction,sub_sub_sub_cancel_right]

theorem contact (T : Rate F.ν) {M c v : ℝ} (ht : 0 ≤ F.t)
    (p : Primitive F.ν F.V (exp F.t) M c C r a F.A)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : r ∈ Icc 0 1)
    (hu : u ∈ Ioc 0 1) (hv : v ∈ Icc u (2*u)) (hR : 128 ≤ u*exp F.t)
    (hM : u/64 ∈ Icc (exp (-(c*M))) (exp (c*M))) (hp : Polar F.V)
    (hV : ∀ i, Reading F.ν (u/64*exp F.t/2) (F.V i)) :
    let b := F.count u - F.count v
    |b| ≤ T.trace C * a * u^(-r) + T.noise C * exp (-(c*M)) ∧
    ∀ w ∈ Ioc (0:ℝ) 1, 64*(T.E.c:ℝ)*u ≤ w → ∀ i,
      let n := ⌊w*exp F.t⌋₊
      let D := T.price C a r u w (c*M)
      prediction (Count.mark (F.annular u v) i - b • spin i) n / amp F.ν F.t ≤ D ∧
      prediction (F.reversed u v i - b • spin i) n / amp F.ν F.t ≤ D := by
  intro b
  have h := Count.prepare T.E.test.free p (exp_pos _) hu hR hr hC ha hM hp hV
  obtain ⟨h₁,h₂⟩ := T.E.physical h (F.clip_cut hu.1) (F.clip_cut (hu.1.trans_le hv.1)) hv
  refine ⟨h₁.trans_eq (by unfold Rate.trace Rate.noise; ring),?_⟩
  intro w hw hs i n D
  have hm : 1 ≤ 64*(T.E.c:ℝ) := by
    have hc : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [hc]
  have huw := (le_mul_of_one_le_left hu.1.le hm).trans hs
  have hlarge : 1 ≤ w*exp F.t :=
    (le_trans (by norm_num : (1:ℝ) ≤ 128) hR).trans (mul_le_mul_of_nonneg_right huw (exp_pos _).le)
  have hx : exp (-(c*M)) ≤ w := hM.1.trans ((div_le_self hu.1.le (by norm_num)).trans huw)
  obtain ⟨hn,hg⟩ := Count.outer_gain T.E (exp_pos _) hR hw.1 hlarge hs
  have h₃ := T.transfer_price (r := r) hC ha hu.1 ht hw hlarge hx hg
  obtain ⟨h₄,h₅⟩ := h₂ n hn i
  exact ⟨(div_le_iff₀ (amp_pos ..)).mpr (h₄.trans h₃),
    (div_le_iff₀ (amp_pos ..)).mpr (h₅.trans h₃)⟩

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
