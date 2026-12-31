module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder

/-! Combine the small transport error at moderate radii with the
crude spatial estimate beyond the linear range of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Tier (Slim lo)
open Recovery.Letter (Word)
open Joining.Transport (reading reading_bound expand_reading Near)
open Carrier.Contact (Words Follows)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : Trace.Strict p} {hq : Trace.Strict q}
    {V : Hilbert p} {W : Hilbert q} {k n N r i : ℕ} {c C d D e E b B ε δ : ℝ}

section

variable {α : ℝ}

def common (c C B D : ℝ) := max (C+2*B) (2*seriesCost c C+6*B+D)

theorem common_pos (c D : ℝ) (hC : 0 < C) (hB : 0 ≤ B) :
    0 < common c C B D :=
  (add_pos_of_pos_of_nonneg hC (by positivity : 0 ≤ 2*B)).trans_le (le_max_left _ _)

theorem Copy.uniform (h : Copy hp hq k N (B*exp (-(b*i))) V W)
    (hk : 2 ≤ k) (hb : 0 < b) (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : 0 < α) (hr : α ≤ min c d) (hs : Spectrum.Separates b (min c d) e α)
    (hv : Slim hp k d (D*exp (e*i)) V) (hw : Slim hq k c C W) :
    Slim hp k α (common c C B D) V := by
  have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (Nat.cast_nonneg i)))
  have h₀ := h.whole (by omega) hw.whole
  refine ⟨h₀.mono ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hB ht) zero_le_two)).trans (le_max_left _ _)),fun r => ?_⟩
  have h₁ := seriesCost_nonneg hc hw.nonneg
  have hu : exp (-(α*i))*exp (-(α*r)) ≤ exp (-(α*r)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ha.le (Nat.cast_nonneg i))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rcases hs.split i r with h'|h'
  · refine (h.increments hk hc hw r).trans ?_
    rw [add_mul,add_mul,← mul_assoc 6]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hD (Real.exp_pos _).le))
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (hr.trans (min_le_left _ _))
        (Nat.cast_nonneg _)))) (by positivity))
      (mul_le_mul_of_nonneg_left (h'.trans hu) (by positivity))
  refine (hv.step r).trans ?_
  rw [mul_assoc]
  have he' := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_right c d) (Nat.cast_nonneg r)))
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    ((mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le).trans (h'.trans hu))
    (by positivity) (by positivity)

end

/-! For a fixed inner box use the target-law readings of the bounded
columns as the common finite approximants. Rare output words are
charged before removing the truncation. -/

section

variable {u : ℕ → Letters A} {hu : ∀ i, Trace.Strict (u i)}
    {X : ∀ i, Hilbert (u i)} {G : ℕ → Hilbert q} {s : ℕ → ℕ} {α : ℝ}

open Meet.Reading.Orbit.Moment (two_le)

theorem follows (hk : 2 ≤ k) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ i, Copy (hu i) hq k (s i) (B*exp (-(b*i))) (X i) (G i))
    (hs : Tendsto s atTop atTop) (hw : ∀ i, Slim hq k c C (G i))
    (hg : Tendsto G atTop (𝓝 W)) : Follows atTop u q X W := by
  have hv := Slim.limit (by omega) hg (.of_forall hw)
  refine Follows.of_close fun η hη => ?_
  obtain ⟨r,hr⟩ := ((Spectrum.exp_small hc (seriesCost c C)).eventually_lt_const hη).exists
  have ht := hv.tail hk hc r
  have hy (y : Word A r) :
      Tendsto (fun i => reading hq r (G i) y) atTop (𝓝 (reading hq r W y)) :=
    (((Hilbert.sample q hq).average (box r) y).continuous.tendsto _).comp hg
  refine ⟨fun i => (Hilbert.tests (u i)).expand (box r) (reading hq r (G i)),
    (Hilbert.tests q).expand (box r) (reading hq r W),Contact.follows_expand hy,?_,?_⟩
  · have he : Tendsto (fun i : ℕ => seriesCost c C * exp (-(c*r)) + 3*(B*exp (-(b*i))))
        atTop (𝓝 (seriesCost c C * exp (-(c*r)))) := by
      simpa only [mul_zero,add_zero] using
        ((Spectrum.exp_small hb B).const_mul 3).const_add (seriesCost c C * exp (-(c*r)))
    filter_upwards [he.eventually_lt_const hr,hs.eventually (eventually_ge_atTop r)] with i hi hi'
    have ha := (h i).local_read (by omega) hi' ((hw i).tail hk hc r)
    exact (two_le hk ha.1).trans (ha.2.trans hi.le)
  rw [expand_reading hq r W]
  exact (two_le hk ht.1).trans (ht.2.trans hr.le)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
