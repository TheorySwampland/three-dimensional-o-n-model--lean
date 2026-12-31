module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A second-moment tail and a higher bound on the whole vector give
a spatial tail in the intervening moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

variable {x : Base β K p}

section

open Meet.Reading.Orbit.Moment (two_le)

theorem rescale_exp (hk : 0 < k) (d : ℝ) (n : ℕ) :
    exp (-(d/k*n))^k = exp (-(d*n)) := by
  have he : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

omit [Nonempty A] in
theorem interpolate (x : Base β K p) (hk : 2 ≤ k)
    (h : Slim x.strict 8 d D V) (hu : NormLE p (2*k) B V) :
    Slim x.strict k (d/k) (D+(B+B)) V := by
  have hD := h.nonneg
  have hB := lpNorm_nonneg.trans hu.2
  have h₀ := slim_lower h (by decide) (by decide : 2 ≤ 8)
  refine ⟨NormLE.mono (lp_exponent (by omega : k ≤ 2*k) hu) ?_,fun r => ?_⟩
  · exact (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_left hD)
  have he := Tier.step_lp (hp := x.strict) (by omega) hu r (r+1)
  rw [mul_comm]
  refine Meet.Reading.Orbit.Moment.dominated hk he.1 (by positivity) (Real.exp_pos _).le ?_
    (he.2.trans (le_add_of_nonneg_left hD))
  rw [rescale_exp (by omega)]
  have ht := (two_le le_rfl
    (Tier.step_lp (hp := x.strict) (by decide) h₀.whole r (r+1)).1).trans (h₀.step r)
  refine ht.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (add_nonneg hB hB)) (Real.exp_pos _).le

end

/-! The high-order output uses the original fixed vector and the
original source. Neither vector is selected as a function of the order. -/

section

variable {H : ℝ} {N : ℕ}

def budget (c C H D : ℝ) := D + (raised c C H D + raised c C H D)

theorem budget_pos (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hD : 0 < D) :
    0 < budget c C H D :=
  hD.trans_le (le_add_of_nonneg_right (add_nonneg
    (raised_nonneg hc hC hH hD.le) (raised_nonneg hc hC hH hD.le)))

theorem Band.bootstrap (g : Band x (2*k) a c C) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hH : 0 ≤ H) (hs : Cut m a c C d H N)
    (hv : Admitted x V) (hz : Admitted x Z) (he : V = x.step V + Z)
    (ht : Slim x.strict 8 d D V) (hu : Slim x.strict (4*(2*k)) d D Z) :
    Slim x.strict k (d/k) (budget c C H D) V :=
  interpolate x hk ht (g.raise (by omega) hc hC hd hH hs hv hz he ht hu)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
