module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the local transfer with the global balance.
At fixed separation the only unsuppressed term is the time
variation of the two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian Stress.Fixed
open Rigid.Special.Source.Reference (spread threshold)

variable {F : Frame} {T : Rate F.ν} {w : Site} {B C D J K P L u s v r x a H d : ℝ}

def innerCost (F : Frame) (T : Rate F.ν) (D J K H e u L : ℝ) :=
  D^2 * T.E.B * J *
    (H * Selection.Observation.Estimate.Single.gain T.E.α
      (4096*Count.inner (exp F.t) u) ⌊K*exp F.t⌋₊) +
    12 * (27 * 9^3) * D^3 * T.E.B^2 * e * L^4

theorem traceEquation (hD : 0 < D) (hc : Gap.Compact.ProductControl F.ν D)
    (p : F.Transition T u u C a r x)
    (hf : Count.Local F.ν T.E.α (4096*Count.inner (exp F.t) u) (F.flux u) H)
    (hd : 0 < d) (hs : 64*(T.E.c:ℝ)*u ≤ d)
    (h : F.Reference w ⌊d*exp F.t⌋₊ J)
    (hi : F.Reference w (Count.inner (exp F.t) u) K) (hK : 0 ≤ K)
    (hw : 8*u ≤ ‖F.position w‖) (hL : ‖F.position w‖ + 4*u ≤ L)
    (ho : |F.traceRatio w (F.flux L)| ≤ P) :
    |F.traceError L u w + F.traceVelocity u w / 2| ≤
      P + F.innerCost T D J d H (K*(C*exp (-x))) u L := by
  have g := p.prepared
  have hu := g.radius.1
  have hm : u ≤ d := (le_mul_of_one_le_left hu.le (show 1 ≤ 64*(T.E.c:ℝ) by
    have ht : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [ht])).trans hs
  have h₁ : 1 ≤ u*exp F.t := (le_trans (by norm_num : (1:ℝ) ≤ 128) g.room)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hm (exp_pos F.t).le)
  have hn := (Count.outer_gain T.E (exp_pos _) g.room hd h₂ hs).1
  have ht := (Nat.le_mul_of_pos_left _ (show 0 < T.E.c by have := T.E.size; omega)).trans hn
  have hb := traceBulk_bound T.E hD hc g hi hw (h₁.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hw,hu,hL] : u ≤ L) (exp_pos F.t).le)) hK
  have ha := h.flux T.E hc hf ht
  have ha' := (h.neg T.E.test.free).flux T.E hc hf ht
  rw [traceError,traceBalance T.E.test.free hu h₁ hL g.scalar.bounded (fun j => (g.vector j).bounded)]
  unfold innerCost
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).2,(abs_le.mp ha').2,
      (abs_le.mp ho).1,(abs_le.mp hb).1,(abs_nonneg _).trans ho,(abs_nonneg _).trans hb],
    by linarith only [(abs_le.mp ha).1,(abs_le.mp ha').1,
      (abs_le.mp ho).2,(abs_le.mp hb).2,(abs_nonneg _).trans ho,(abs_nonneg _).trans hb]⟩

theorem Chain.calibrate (h : F.Chain T C a r x u B) (hu : 0 < u) (hb : u ≤ B)
    (hd : 0 < d) (hs : 64*(T.E.c:ℝ)*B ≤ d)
    (hr : r ≤ T.E.α/2) (he : exp (-(x/2)) ≤ u)
    (hc : Gap.Compact.ProductControl F.ν D)
    (hw : F.Reference w ⌊d*exp F.t⌋₊ J) (hJ : 0 ≤ J)
    (hL : ‖F.position w‖ + 32*B ≤ L)
    (hh : |F.traceError L u w + F.traceVelocity u w/2| ≤ K) :
    |F.traceError L B w + F.traceVelocity u w/2| ≤ K +
      D^2*T.E.B*J*F.traceFee T C a x d*dyadicCost (T.E.α/2)*B^(T.E.α/2) := by
  have ht := h.trace hu hb hd hs hr he hc hw hJ hL
  rw [show F.traceError L B w + F.traceVelocity u w/2 =
      (F.traceError L u w + F.traceVelocity u w/2) -
        (F.traceError L u w - F.traceError L B w) by ring]
  exact (abs_sub ..).trans (add_le_add hh ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
