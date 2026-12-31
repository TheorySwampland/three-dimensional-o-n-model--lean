module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescope both holes of the true axial reference quotient.
The gain from transferring the marked leg pays the entire annular
series with a positive power at its largest radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open Selection.Observation.Estimate.Single (gain)

variable {F : Frame} {T : Rate F.ν} {w : Site} {D J C a r x L u v b l d : ℝ} {n : ℕ}

def traceError (F : Frame) (L u : ℝ) (w : Site) := F.count u - F.traceSum L u w / 2

theorem Reference.adjacent (h : F.Reference w n J)
    (hc : Gap.Compact.ProductControl F.ν D) (p : F.Transition T u v C a r x)
    (hn : T.E.c*(4096*Count.inner (exp F.t) u) ≤ n)
    (hL : ‖F.position w‖ + 32*v ≤ L) :
    |F.traceError L u w - F.traceError L v w| ≤
      D^2 * T.E.B * J * (T.trace C*a*u^(-r)*Selection.Observation.Estimate.Single.gain T.E.α (4096*Count.inner (exp F.t) u) n +
        T.E.B*T.noise C*exp (-x)) := by
  have g := p.prepared
  have hu := g.radius.1
  have ht := T.E.physical g (F.clip_cut hu) (F.clip_cut (hu.trans_le p.adjacent.1)) p.adjacent
  have hi := T.E.direct (F.clip v - F.clip u) (Count.inner_bounds g.room).1
    g.scalar g.inner_scalar
  have hm : 4096*Count.inner (exp F.t) u ≤ n :=
    (Nat.le_mul_of_pos_left _ (show 0 < T.E.c by have := T.E.size; omega)).trans hn
  have hs := hi.support.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hm))
  have hp := (ht.2 n hn 0).1
  have h₁ := h.bound T.E hc hi.scalar.bounded hs hp
  have h₂ := (h.neg T.E.test.free).bound T.E hc hi.scalar.bounded hs hp
  rw [traceError,traceError,sub_sub_sub_comm,← sub_div,
    traceSum_gap T.E.test.free g.scalar.bounded hu p.adjacent g.room hL]
  unfold Rate.trace Rate.noise annular
  change |F.count u - F.count v - _| ≤ _
  simp only [count,Frame.flux]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2],
    by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1]⟩

def traceFee (F : Frame) (T : Rate F.ν) (C a x d : ℝ) :=
  T.trace C*a * 128^T.E.α / d^T.E.α + T.E.B*T.noise C*exp (-(x/2))

theorem Transition.traceFee_bound (p : F.Transition T u v C a r x)
    (hd : 0 < d) (hs : 64*(T.E.c:ℝ)*u ≤ d)
    (hr : r ≤ T.E.α/2) (he : exp (-(x/2)) ≤ u) :
    T.trace C*a*u^(-r)*Selection.Observation.Estimate.Single.gain T.E.α (4096*Count.inner (exp F.t) u) ⌊d*exp F.t⌋₊ +
      T.E.B*T.noise C*exp (-x) ≤ F.traceFee T C a x d * v^(T.E.α/2) := by
  have hu := p.prepared.radius.1
  have hp := p.prepared.radius.2
  have hB := T.E.positive
  have hC := p.cost
  have ha := p.size
  have hV := Count.volumeCost_pos
  have h₁ : 0 ≤ T.trace C := by unfold Rate.trace; positivity
  have h₂ : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  have h₃ := T.E.test.gain
  have hh : u ≤ d := (le_mul_of_one_le_left hu.le (show 1 ≤ 64*(T.E.c:ℝ) by
    have hc : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [hc])).trans hs
  have hl : 1 ≤ d*exp F.t := (le_trans (by norm_num : (1:ℝ) ≤ 128) p.prepared.room).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  have hg := (Count.outer_gain T.E (exp_pos _) p.prepared.room hd hl hs).2
  have hf := rpow_le_rpow hu.le p.adjacent.1 (half_pos h₃).le
  have hz : u^(-r)*u^T.E.α ≤ v^(T.E.α/2) := by
    rw [← rpow_add hu]
    exact (rpow_le_rpow_of_exponent_ge hu hp (by linarith only [hr] :
      T.E.α/2 ≤ -r+T.E.α)).trans hf
  have hn : exp (-(x/2)) ≤ v^(T.E.α/2) := by
    refine he.trans (le_trans ?_ hf)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hu hp
      (by linarith only [T.E.test.small] : T.E.α/2 ≤ 1)
  rw [traceFee,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_) ?_
  · rw [div_rpow hu.le hd.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    exact le_of_eq (by ring)
  rw [show exp (-x) = exp (-(x/2))*exp (-(x/2)) by rw [← exp_add]; congr 1; ring,
    ← mul_assoc (T.E.B*T.noise C)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem Chain.trace (h : F.Chain T C a r x l b) (hl : 0 < l) (hb : l ≤ b)
    (hd : 0 < d) (hs : 64*(T.E.c:ℝ)*b ≤ d)
    (hr : r ≤ T.E.α/2) (he : exp (-(x/2)) ≤ l)
    (hc : Gap.Compact.ProductControl F.ν D)
    (hw : F.Reference w ⌊d*exp F.t⌋₊ J) (hJ : 0 ≤ J)
    (hL : ‖F.position w‖ + 32*b ≤ L) :
    |F.traceError L l w - F.traceError L b w| ≤
      D^2*T.E.B*J*F.traceFee T C a x d*dyadicCost (T.E.α/2)*b^(T.E.α/2) := by
  have p := h l ⟨le_rfl,hb⟩ l ⟨le_rfl,by linarith only [hl]⟩
  have hB := T.E.positive
  have hC := p.cost
  have ha := p.size
  have hV := Count.volumeCost_pos
  have hK : 0 ≤ D^2*T.E.B*J*F.traceFee T C a x d := by
    unfold traceFee Rate.trace Rate.noise
    positivity
  refine dyadic hl hb (half_pos T.E.test.gain) hK (fun u => F.traceError L u w) ?_
  intro u v hu huv hv hvu
  have hh := h u ⟨hu,huv.trans hv⟩ v ⟨huv,hvu⟩
  have hs' := (mul_le_mul_of_nonneg_left (huv.trans hv)
    (show 0 ≤ 64*(T.E.c:ℝ) by positivity)).trans hs
  have hm : u ≤ d := (le_mul_of_one_le_left (hl.le.trans hu) (show 1 ≤ 64*(T.E.c:ℝ) by
    have ht : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [ht])).trans hs'
  have h₁ : 1 ≤ d*exp F.t := (le_trans (by norm_num : (1:ℝ) ≤ 128) hh.prepared.room).trans
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
  have hn := (Count.outer_gain T.E (exp_pos _) hh.prepared.room hd h₁ hs').1
  refine (hw.adjacent hc hh hn (by linarith only [hv,hL])).trans ?_
  rw [mul_assoc (D^2*T.E.B*J)]
  exact mul_le_mul_of_nonneg_left (hh.traceFee_bound hd hs' hr (he.trans hu)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
