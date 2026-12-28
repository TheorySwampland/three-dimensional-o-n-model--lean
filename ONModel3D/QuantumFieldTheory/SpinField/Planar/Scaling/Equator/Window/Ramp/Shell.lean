module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Iteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average of the finite-volume residual information through a
stack of shells. The start-up power and contraction exponent are
uniform in the chosen number of shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Filter
open scoped ENNReal
open Stress.Fixed.Construction.Mesh.Height.Minimum (measurable_cube)

variable {ν : Channel.State} {n p B : ℕ} {M δ m X C α : ℝ}

/-- The first power is allowed to be large. Each step compares a
true-spin plan with magnetic observations and two auxiliary panels. -/
structure Bounds (g : Problem n M δ m B) (X : ℝ) (p : ℕ) (α C : ℝ) : Prop where
  initial : ∀ u ∈ cube (Fin n), g.amount X 0 u ≤ ENNReal.ofReal (C * m ^ p)
  step : ∀ i : Fin n, ∀ u ∈ cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
    Nonempty (Trial g X i u (ENNReal.ofReal ((m ^ α)⁻¹ / 2)) (ENNReal.ofReal (C / m ^ 2)) Ω)

theorem Bounds.final {g : Problem n M δ m B} (h : Bounds g X p α C)
    (hB : 0 < B) (hδ : 0 < δ) (hc : 0 < C)
    (hn : ((p + 1 : ℕ) : ℝ) ≤ α * n) (hm : 1 ≤ m) (hα : 2 ≤ m ^ α) :
    (∫⁻ u in cube (Fin n), ENNReal.ofReal
      (cmi (White.H g.μ X) (truth g.P) (truth g.J ∪ (g.Y u).read) (truth g.Q))) ≤
        ENNReal.ofReal (9 * C / m) := by
  have hp : 0 < m := by linarith
  refine le_trans ?_ (decay hc hn hm hα (g.amount X) h.initial ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurable_cube (Fin n))] with u hu
    exact ENNReal.ofReal_le_ofReal (g.terminal X hB hu)
  · intro i u hu
    obtain ⟨Ω, inst, ⟨T⟩⟩ := h.step i u hu
    have ha : ENNReal.ofReal ((m ^ α)⁻¹ / 2) + ENNReal.ofReal ((m ^ α)⁻¹ / 2) =
        ENNReal.ofReal ((m ^ α)⁻¹) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have he : ENNReal.ofReal (C / m ^ 2) + ENNReal.ofReal (C / m ^ 2) +
        ENNReal.ofReal (C / m ^ 2) + ENNReal.ofReal (C / m ^ 2) = ENNReal.ofReal (4 * C / m ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    exact (T.average hB hδ hu).trans_eq (by rw [ha, he])

/-- Geometry and the two numerical powers are fixed before m and
the lattice radius. Both sides of the central cube are covered by
the same estimates. -/
def Input (ν : Channel.State) : Prop :=
  ∃ (p : ℕ) (α : ℝ), 0 < α ∧ ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ g : Problem n M δ m B, Bounds g (boxSum ν B) p α C

theorem average (h : Input ν) : Average ν := by
  obtain ⟨p, α, hα, hs⟩ := h
  obtain ⟨n, hn, hl⟩ := choose_count p hα
  refine ⟨n, hn, ?_⟩
  intro M hM δ hδ
  obtain ⟨C, hc, hd⟩ := hs n hn M hM δ hδ
  refine ⟨9*C, by positivity, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 1,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 2)] with m hb hm ha
  filter_upwards [hb, eventually_ge_atTop 1] with B hg hB
  intro y σ q hq L h₁ h₂ P Q J S hp hr hQ hJ hk hS a b d Y hw ht
  let g : Problem n M δ m B :=
    ⟨y,σ,q,hq,L,h₁,h₂,P,Q,J,S,hp,hr,hQ,hJ,hk,hS,a,b,d,Y,hw,ht⟩
  exact (hg g).final hB hδ hc hl hm ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
