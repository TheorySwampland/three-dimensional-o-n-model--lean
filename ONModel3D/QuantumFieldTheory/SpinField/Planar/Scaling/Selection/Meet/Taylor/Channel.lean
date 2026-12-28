module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import Mathlib.Tactic.Ring

/-! Whole fine windows in the actual XY letter channel. A fine
window may strictly contain the support of the coarse output. Its
extra sites are kept inside the posterior, so that the observation
can be any function of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open Reference Reading Finset UniqueCFT.Report
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} {K : Channel b A} {S V : Finset Site}

def kernel (h : K.support S ⊆ V) (x : ↥V → A) := K.block S (Reading.project h x)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem push (h : K.support S ⊆ V) (hq : ∀ W x, 0 < entries q W x) (y : ↥S → A) :
    ((table q hq V).bind (kernel h)).mass y = entries (K.push q) S y := by
  rw [K.update,Law.bind_mass,Law.mean]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := Reading.project (A := A) h) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  change _ = q.toMeasure.real (event (K.support S) z) * _
  rw [← fiber q.toMeasure h z,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  change entries q V x * (K.block S (Reading.project h x)).mass y = _
  rw [(mem_filter.mp hx).2]
  rfl

theorem push_mean (h : K.support S ⊆ V) (hq : ∀ W x, 0 < entries q W x) (g : (↥S → A) → ℝ) :
    ((table q hq V).bind (kernel h)).mean g = ∑ y, entries (K.push q) S y * g y := by
  simp only [Law.mean,push]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} (Q : Sample B q)

theorem reverse (h : K.support S ⊆ V) (y : ↥S → A) (f : (↥V → A) → ℝ) :
    ((table q Q.positive V).posterior (kernel h) y).mean f =
      Reverse.average K q S Q y (B.expand V f) := by
  apply mul_left_cancel₀ (((table q Q.positive V).bind (kernel h)).positive y).ne'
  have hy : 0 < entries (K.push q) S y :=
    (((table q Q.positive V).bind (kernel h)).positive y).trans_eq (push h Q.positive y)
  rw [Law.posterior_mean,push,Reverse.average,_root_.smul_apply,
    smul_eq_mul,mul_inv_cancel_left₀ hy.ne',_root_.sum_apply,Law.mean]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := Reading.project (A := A) h) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  change _ = entries q (K.support S) z * (K.block S z).mass y *
    Q.average (K.support S) z (B.expand V f)
  rw [mul_right_comm,← Q.marginal h z,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  change entries q V x * ((K.block S (Reading.project h x)).mass y * f x) = _
  rw [(mem_filter.mp hx).2,Q.average_expand (show V ⊆ V from le_rfl)]
  change _ = entries q V x * f x * _
  ring

theorem actual_report [Nonempty A] {p : Letters A} (hk : K.push q = p)
    (h : K.support S ⊆ V) (y : ↥S → A) (f : (↥V → A) → ℝ) :
    ((table q Q.positive V).posterior (kernel h) y).mean f =
      (Hilbert.sample p (Reverse.positive hk)).average S y
        (Reverse.posterior Q hk (B.expand V f)) := by
  rw [Reverse.report,reverse Q h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
