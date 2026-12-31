module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recenter the common finite comparison at each index of a
logarithmic interval. The free radius is the square root of the
original detector scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {D : Detector A X} {κ r L : ℝ}

open Chain.Scale.Report
open Asymptotics

theorem window_bound (h : Linked l w m K v κ D p q) (hL : 0 < L) :
    ∃ T > (0:ℝ), ∀ᶠ s in l, L * window (size D p q w m) s ≤ T * window w s := by
  obtain ⟨C,hC,hb⟩ := h.length.exists_pos
  refine ⟨L*C,mul_pos hL hC,?_⟩
  filter_upwards [hb.bound,h.positive.large,h.speed.large] with s hs ha hw
  rw [Real.norm_of_nonneg (zero_le_one.trans ha),Real.norm_of_nonneg (zero_le_one.trans hw)] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hL.le

theorem sample (h : Linked l w m K v κ D p q) (hL : 0 < L) :
    ∃ T > (0:ℝ), ∀ P : Gain.Test w T → Prop, (∀ᶠ s in Gain.sample l w m T, P s) →
      ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
        ∃ hi : (i.natAbs:ℝ) ≤ T*window w s, P (⟨s,i,hi⟩,√(size D p q w m s)) := by
  obtain ⟨T,hT,ht⟩ := window_bound h hL
  refine ⟨T,hT,fun P hp => ?_⟩
  obtain ⟨δ,hδ,hp⟩ := Gain.uniform hp
  have ha := h.positive
  filter_upwards [ht,hp,h.speed.pos,ha.zero.eventually_le_const one_pos,
    ha.zero.eventually_le_const (pow_pos hδ 2)] with s ht hp hw hs hs' i hi
  have hx : w s^m ≤ size D p q w m s := le_add_of_nonneg_left (norm_nonneg _)
  have hu := pow_pos hw m
  refine ⟨hi.trans ht,hp i (hi.trans ht) _ ?_ (Real.sqrt_le_iff.mpr ⟨hδ.le,hs'⟩)⟩
  rw [mul_comm 2,pow_mul]
  exact (pow_le_of_le_one hu.le (hx.trans hs) two_ne_zero).trans
    (hx.trans (Real.le_sqrt_of_sq_le (pow_le_of_le_one (hu.le.trans hx) hs two_ne_zero)))

theorem control (h : Linked l w m K v κ D p q) (hk : 2 ≤ k)
    (hL : 0 < L) {B : ℝ} (hB : 0 < B) (T : ℝ) :
    ∃ t : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
    ∀ hi : (i.natAbs:ℝ) ≤ T*window w s,
      let z : Gain.Test w T := (⟨s,i,hi⟩,√(size D p q w m s))
      let a := size D p q w m s
      a ≤ Gain.price D p q z ∧ Gain.price D p q z ≤ a^((1:ℝ)/2) ∧
        Gain.controls D p q k t (1/2) B z := by
  obtain ⟨t,ht⟩ := distances h hk
  have ha := h.positive
  refine ⟨t,?_⟩
  filter_upwards [ht _ (add_pos hL hB) (1/2) (by norm_num),
    detector h hL (show (3:ℝ)/4 < 1 by norm_num),ha.pos,ha.zero.eventually_le_const one_pos,
    absorb ha (show (1:ℝ)/2 < 3/4 by norm_num) 2] with s hs hg hp hu ht i hi h' z a
  have he : Gain.price D p q z = ‖gap D p q s i‖ + a := by
    change _ + (√a)^2 = _
    rw [Real.sq_sqrt hp.le]
    rfl
  have h₀ : a ≤ Gain.price D p q z := by rw [he]; exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨h₀,?_,fun j hj => ?_⟩
  · rw [he]
    rw [two_mul] at ht
    have hx : a ≤ a^((3:ℝ)/4) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hu
        (show (3:ℝ)/4 ≤ 1 by norm_num)
    exact (add_le_add (hg i hi) hx).trans ht
  have hb : 1-log (Gain.price D p q z) ≤ window (size D p q w m) s :=
    sub_le_sub_left (Real.log_le_log hp h₀) _
  have hx : ((i+j).natAbs:ℝ) ≤ (L+B)*window (size D p q w m) s := by
    rw [add_mul]
    refine le_trans ?_ (add_le_add hi (hj.trans (mul_le_mul_of_nonneg_left hb hB.le)))
    exact_mod_cast Int.natAbs_add_le i j
  exact (hs (i+j) hx).trans (Real.rpow_le_rpow hp.le h₀ (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
