module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single precision suffices for clipping, conditional separation,
and projection. The costs depend on the order, and never on the
number of possible words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Letter (Word)
open scoped Classical

structure Budget (P : Precision) (d : ℕ) : Prop where
  separation : 2*cost d ≤ P.H
  projection : 2*loss d ≤ P.H
  clipping : loss d*4^d ≤ P.H
  recovery : (2:ℝ)^(d+1) ≤ P.H

variable {X Y I Z : Type} [Fintype X] {m n N d k : ℕ} {b : X → Z} {P : Precision}

def order (d k : ℕ) := 2^(d+1)*(2^d*k)
def exponent (d : ℕ) := 12*(d+1)+1

theorem order_pos (d : ℕ) (hk : 0 < k) : 0 < order d k := by unfold order; positivity

private theorem pay {C : ℝ} (hC : C ≤ P.H) (j : ℕ) :
    C*P.H^j*P.E ≤ P.err (j+1) := by
  rw [Precision.err,pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (P.pow_pos j).le) P.positive.le

theorem Budget.replace (h : Budget P d) (hk : 0 < k) {p : Law X} (u : X → I)
    {A B f g : X → ℝ}
    (ha : Moment p (order d k) (P.H^6) A)
    (hb : ∀ y, |B y| ≤ P.H^6) (hg : ∀ y, |g y| ≤ P.H^6)
    (hd : Moment p (order d k) (P.err 6) (A-B))
    (he : Moment p (order d k) (P.err 6) (f-g)) :
    Moment p k (P.err (exponent d))
      (fun x => response p u d A f x - response p u d B g x) := by
  rw [Precision.err,mul_comm] at hd he
  refine (change_bound u (n := d) hk P.positive.le ha
    (Moment.uniform _ _ (P.pow_pos 6).le hb) (Moment.uniform _ _ (P.pow_pos 6).le hg)
    hd he).mono ?_
  refine le_trans ?_ ((pay h.clipping (6*(d+1))).trans (P.err_mono (by unfold exponent; omega)))
  rw [pow_mul,pow_succ]
  exact le_of_eq (by ring)

variable {p : Law (Word X N)} {hh : box n ⊆ box N} {ε : ℝ} {A B f : Word X N → ℝ}

theorem Budget.outer (h : Budget P d) (hk : 0 < k)
    (hs : Shield p b m hh ε) (hε : ε ≤ P.E^k)
    (hA : ∀ x, |A x| ≤ P.H^6) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A)
    (hB : ∀ x, |B x| ≤ P.H^6) (hb : Exterior b n B)
    (hf : ∀ x, |f x| ≤ P.H^6) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) f) :
    Moment p k (P.err (exponent d))
      (fun x => response p (terminal b) d (A+B) f x - response p (terminal b) d A f x) := by
  refine (cancel_shield hs hk P.positive.le hε (P.pow_one_le _) hA ha hB hb hf hr d).mono ?_
  refine le_trans ?_ (pay h.separation (12*(d+1)))
  rw [pow_mul,pow_succ]
  exact le_of_eq (by ring)

theorem Budget.inner [Fintype Y] (h : Budget P d) (hk : 0 < k)
    (hs : Shield p b m hh ε) (hε : ε ≤ P.E^(2^d*k))
    {q : Law Y} {u : Word X N → Y} {v : Y → I} {a g : Y → ℝ}
    (hu : Image p q u) (ht : Sees (terminal b) (v ∘ u)) (hi : Sees (v ∘ u) (innerOutput b hh))
    (hf : ∀ y, |a y| ≤ P.H^6) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (a ∘ u))
    (hg : ∀ y, |g y| ≤ P.H^6) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ u)) :
    Moment p k (P.err (exponent d))
      (fun x => response p (terminal b) d (a ∘ u) (g ∘ u) x - response q v d a g (u x)) := by
  refine (project hs hu ht hi hk P.positive.le hε (P.pow_pos _) (P.pow_pos _) hf ha hg hr).mono ?_
  refine le_trans ?_ ((pay h.projection (6*(d+1))).trans (P.err_mono (by unfold exponent; omega)))
  rw [pow_mul,pow_succ]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
