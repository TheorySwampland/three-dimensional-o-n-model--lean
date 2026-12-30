module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Marks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the short boxes, global distance controls the moment of every observed report. A separated selection then controls each exceptional layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Meet.Reading (record)
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m M : ℕ} {r : Route A (Word A m)}
    {η κ y ε d Q : ℝ} {p q : ℕ → Letters A}

namespace Rate

def thin (u : Rate ν η M) (y ε d : ℝ) : Price :=
  u.price d (quota M*volume (spacing (ε/20) d)) (d^(5*y)) d (d^(6*(M:ℝ)+1))

theorem thin_paid (u : Rate ν η M) (hν : IsFreeBoundaryState betaChi ν)
    (hy : 0 < y) (hy' : y ≤ 1/30) (hε : 0 < ε) (r : Route A (Word A m)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Paid ν (u.thin y ε d) r := by
  apply eventually_paid (w := u.thin y ε)
  intro F B _ _ _ _ _ _ _ _
  have hw := selection (A := F × B) hν u (show 0 < ε/20 by positivity)
  filter_upwards [close_to_zero one_pos,hw,mark_small hy',u.small (Fintype.card F)]
    with d hd hs he hc
  refine ⟨hc,?_⟩
  intro z z' hz hz' P hP hn T S hg hS
  have ht := rpow_pos_of_pos hd.1 (5*y)
  have ht' := rpow_le_one hd.1.le hd.2.le (show 0 ≤ 5*y by positivity)
  have h := sparse_of_selection (hs z hz) (hs z' hz') hP hn hg hS ht ht' he
  rw [add_halves] at h
  exact h

omit [Nonempty A] in
theorem moment (u : Rate ν η M) (m t a : ℕ) : ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ p q : Letters A, distance 2 a p q ≤ d →
      (record p q (box (radius m t (u.h d)))).moment 2 ≤ d := by
  have h := (((Poly.const zero_le_one).add (u.poly_radius m t)).pow a).pow 2
  filter_upwards [close_to_zero one_pos,h.absorb one_pos] with d hd hu p q hp
  rw [Real.rpow_one] at hu
  let n := radius m t (u.h d)
  refine (Report.moment_le (by decide : 0 < 2) a p q n).trans ?_
  have hq : 0 ≤ (1+(n:ℝ))^a := by positivity
  refine (pow_le_pow_left₀ (mul_nonneg hq (distance_nonneg ..))
    (mul_le_mul_of_nonneg_left hp hq) 2).trans ?_
  rw [mul_pow,pow_two d,← mul_assoc]
  exact mul_le_of_le_one_left hd.1.le hu

theorem guarded {u : Rate ν η M} (hm : 1 ≤ m) (hκ : 0 < κ) (hε : 0 < ε)
    (hf : Frame r.length (radius m r.length (u.h d)) (u.h d) d Q)
    (hs : Screening ν η (u.h d) (u.error d)) (ha : Paid ν (u.thin y ε d) r)
    (hk : ((u.thin y ε d).k:ℝ) ≤ d^(-(ε/2)))
    (hp : Backed ν m r η κ (u.h d) p) (hq : Backed ν m r η κ (u.h d) q)
    (hd : ∀ i ≤ u.h d, (record (p i) (q i) (box (radius m r.length (u.h d)))).moment 2 ≤ d)
    {W : Finset Site} (hW : W ⊆ box (outer d)) :
    ∃ k : ℕ, Cover p q (radius m r.length (u.h d)) (u.h d) (record (p 0) (q 0) W)
      (length r.length (u.h d) W) (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k ∧
      (k:ℝ) ≤ Q*d^(-(ε/2)) := by
  have a := schedule (u := u) hm hf.pos hs ha
  have hb := a.build hκ hp hq hd (hW.trans (Critical.Cut.box_subset hf.reaches)) (hf.fits hW)
  have hu := one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
    (show -(ε/2) ≤ 0 by linarith only [hε])
  exact ⟨_,Built.cover (hb.weaken le_rfl le_rfl hf.budget),hf.badges hu hk⟩

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
