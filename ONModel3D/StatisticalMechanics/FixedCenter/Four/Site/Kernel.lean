module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Reflect
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Sphere
import Mathlib.Tactic

/-! A representation of the conditional second harmonic as an integral of
the sign-factorized response. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate PhaseDiagram
open Moderate.Site (heap rest tilt sliceLaw slice_integrable)
open Large.Radial (slant)

variable {N : ℕ+} {a b c : Fin N}
  {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T) (hab : a ≠ b)
  (S : Finset (Vertex T)) (σ : Vertex T → Spin N)

def probe (t : Spin N) : ℝ := 2 * t.val a * t.val b * heap β p s h x hab S σ (turn hab t)

def kernel (a b : Fin N) (t : Spin N) (τ : Vertex T → Spin N) : ℝ :=
  common β p s x a b t τ * Large.Sign.average a (signal β p h x a (t.val a)) τ *
    Large.Sign.average b (signal β p h x b (t.val b)) τ

theorem continuous_probe : Continuous (probe β p s h x hab S σ) :=
  ((continuous_const.mul (Moderate.Site.continuous_spin a)).mul
    (Moderate.Site.continuous_spin b)).mul
    ((Moderate.Site.continuous_heap β p s h x hab S σ).comp (turn hab).continuous)

theorem continuous_signal (a : Fin N) (z : ℝ) : Continuous (signal β p h x a z) :=
  continuous_response _ _ _ _ _ _ _ _

theorem continuous_kernel (a b : Fin N) (t : Spin N) : Continuous (kernel β p s h x a b t) :=
  ((continuous_common β p s x a b t).mul (Large.Sign.continuous_average
    (continuous_signal β p h x a (t.val a)))).mul
    (Large.Sign.continuous_average (continuous_signal β p h x b (t.val b)))

theorem continuous_raw (a b : Fin N) (t : Spin N) : Continuous (raw β p s h x a b t) := by
  have hc (k : Fin N) : Continuous fun τ : Vertex T → Spin N =>
      Real.exp (part β p h x k τ) *
        (t.val k * Real.exp (((τ (.inl x)).val k + h * slant) * t.val k)) :=
    (continuous_axis k source (sink p) (bonds β x) (fieldAt h x)).rexp.mul
      (continuous_const.mul ((((Moderate.Site.continuous_spin k).comp (show Continuous (fun τ : Vertex T → Spin N => τ (.inl x)) from continuous_apply _)).add
        continuous_const).mul continuous_const).rexp)
  exact ((continuous_common β p s x a b t).mul (hc a)).mul (hc b)

theorem probe_eq (t : Spin N) :
    probe β p s h x hab S σ t = ∫ τ, raw β p s h x a b t τ ∂sliceLaw hab S σ := by
  have hc : Continuous (fun τ : Vertex T → Spin N => Real.exp (rest β p a b s h x τ) *
      Real.exp (tilt a b s h (τ (.inl x)) (turn hab t))) :=
    (Moderate.Site.continuous_rest β p a b s h x).rexp.mul
      (Moderate.Site.continuous_tilt s h (show Continuous (fun τ : Vertex T → Spin N => τ (.inl x)) from continuous_apply _) continuous_const).rexp
  rw [probe, heap, ← integral_turn hab S σ hc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [rest_turn, tilt_turn, raw, common, Real.exp_add]
  ring

theorem sym_probe (t : Spin N) :
    sym a (sym b (probe β p s h x hab S σ)) t =
      ∫ τ, kernel β p s h x a b t τ ∂sliceLaw hab S σ := by
  have hi (z : Spin N) := slice_integrable hab S σ (continuous_raw β p s h x a b z)
  rw [show probe β p s h x hab S σ = _ from funext (probe_eq β p s h x hab S σ),
    sym_inside_two a b _ hi]
  simp only [sym_raw β p s h x hab]
  exact integral_factors hab S σ (continuous_common β p s x a b t)
    (continuous_signal β p h x a (t.val a)) (continuous_signal β p h x b (t.val b))
    (common_blind _ _ _ _ (Or.inl rfl) _) (common_blind _ _ _ _ (Or.inr rfl) _)
    (response_blind hab _ _ _ _ _ _ _) (response_blind hab.symm _ _ _ _ _ _ _)

theorem integral_probe (hca : c ≠ a) (hcb : c ≠ b) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ t, ((t.val a ^ 2 - t.val b ^ 2) * ψ (t.val c)) * heap β p s h x hab S σ t ∂sphereLaw N =
      ∫ t, sym a (sym b (probe β p s h x hab S σ)) t * ψ (t.val c) ∂sphereLaw N := by
  have hc := continuous_probe β p s h x hab S σ
  rw [sym_integral hca (continuous_sym b hc) hψ, sym_integral hcb hc hψ,
    ← (rotateSpin_measurePreserving (Five.Harmonic.eighth hab)).integral_comp
      (turn hab).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (((turn hab t).val a ^ 2 - (turn hab t).val b ^ 2) * ψ ((turn hab t).val c)) *
    heap β p s h x hab S σ (turn hab t) = _
  simp only [turn_second, turn_other hab hca hcb, probe]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
