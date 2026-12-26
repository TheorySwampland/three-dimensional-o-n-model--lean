module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Exterior
import Mathlib.Tactic

/-! Averaging the two signs of the pendant itself replaces each signed
exponential by its hyperbolic sine. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate PhaseDiagram
open Moderate.Site (reflect reflect_self reflect_other sphere_integrable)
open Large.Radial (slant)

variable {N : ℕ+} {a b c : Fin N}

def sym (a : Fin N) (F : Spin N → ℝ) (t : Spin N) : ℝ :=
  (F t + F (reflect a t)) / 2

theorem continuous_sym (a : Fin N) {F : Spin N → ℝ} (hF : Continuous F) :
    Continuous (sym a F) :=
  (hF.add (hF.comp (reflect a).continuous)).div_const _

theorem sym_integral (hca : c ≠ a) {F : Spin N → ℝ} (hF : Continuous F)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ t, sym a F t * ψ (t.val c) ∂sphereLaw N =
      ∫ t, F t * ψ (t.val c) ∂sphereLaw N := by
  let G (t : Spin N) := F t * ψ (t.val c)
  have hG : Continuous G := hF.mul (hψ.comp (Moderate.Site.continuous_spin c))
  have he : ∫ t, G (reflect a t) ∂sphereLaw N = ∫ t, G t ∂sphereLaw N :=
    (rotateSpin_measurePreserving (Large.Sign.isometry a (-1))).integral_comp
      (reflect a).measurableEmbedding G
  have hi : Integrable (fun t => G (reflect a t)) (sphereLaw N) :=
    sphere_integrable (hG.comp (reflect a).continuous)
  calc
    _ = ∫ t, (G t + G (reflect a t)) / 2 ∂sphereLaw N := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [sym, G, reflect_other _ hca]
      ring
    _ = _ := by
      rw [integral_div, integral_add (sphere_integrable hG) hi, he]
      change ((∫ t, G t ∂sphereLaw N) + _) / 2 = ∫ t, G t ∂sphereLaw N
      ring

theorem sym_inside {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : Fin N) (F : Spin N → Ω → ℝ) (hi : ∀ t, Integrable (F t) μ) (t : Spin N) :
    sym a (fun t => ∫ ω, F t ω ∂μ) t = ∫ ω, sym a (fun t => F t ω) t ∂μ := by
  simp only [sym, integral_div, integral_add (hi _) (hi _)]

theorem sym_inside_two {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b : Fin N) (F : Spin N → Ω → ℝ) (hi : ∀ t, Integrable (F t) μ) (t : Spin N) :
    sym a (sym b (fun t => ∫ ω, F t ω ∂μ)) t =
      ∫ ω, sym a (sym b (fun t => F t ω)) t ∂μ := by
  rw [show sym b (fun t => ∫ ω, F t ω ∂μ) = _ from funext (sym_inside b F hi)]
  exact sym_inside a (fun t ω => sym b (fun t => F t ω) t)
    (fun y => ((hi y).add (hi (reflect b y))).div_const 2) _

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T)

def raw (a b : Fin N) (t : Spin N) (τ : Vertex T → Spin N) : ℝ :=
  common β p s x a b t τ *
    (Real.exp (part β p h x a τ) * (t.val a * Real.exp (((τ (.inl x)).val a + h * slant) * t.val a))) *
    (Real.exp (part β p h x b τ) * (t.val b * Real.exp (((τ (.inl x)).val b + h * slant) * t.val b)))

def signal (a : Fin N) (z : ℝ) : (Vertex T → Spin N) → ℝ :=
  response a source (sink p) (bonds β x) (fieldAt h x) (.inl x) (h * slant) z

theorem common_reflect (hab : a ≠ b) {k : Fin N} (hk : k = a ∨ k = b) (t : Spin N)
    (τ : Vertex T → Spin N) :
    common β p s x a b (reflect k t) τ = common β p s x a b t τ := by
  rw [common, common, local_reflect hab hk]

theorem sym_raw (hab : a ≠ b) (τ : Vertex T → Spin N) (t : Spin N) :
    sym a (sym b (fun t => raw β p s h x a b t τ)) t =
      common β p s x a b t τ *
        signal β p h x a (t.val a) τ * signal β p h x b (t.val b) τ := by
  have ha := common_reflect β p s x hab (k := a) (Or.inl rfl)
  have hb := common_reflect β p s x hab (k := b) (Or.inr rfl)
  simp only [sym, raw, signal, response, part, ha, hb, reflect_self, reflect_other _ hab,
    reflect_other _ hab.symm, mul_neg, Real.sinh_eq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
