module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative prices for an actual shell of the old panel. Its
starting precision can depend on the site, and the height changes
all active entries at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open ProbabilityTheory
open scoped ENNReal


namespace Problem

variable {n B : ℕ} {M δ m X : ℝ} (g : Problem n M δ m B)

abbrev Coordinates (i : Fin n) := ↥(g.ring i) × Fin 2

def color (i : Fin n) (z : g.Coordinates i) (σ : Channel.Field) :=
  Channel.signal z.1.val σ z.2

def initialWeight (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (z : g.Coordinates i) :=
  (g.Y (Function.update u i 0)).weight z.1.val / X

def velocity (X : ℝ) (i : Fin n) (z : g.Coordinates i) := g.d z.1.val i / X

theorem color_continuous (i : Fin n) (z : g.Coordinates i) :
    Continuous (g.color i z) :=
  (continuous_apply z.2).comp (Channel.continuous_signal z.1.val)

theorem curve_eq (X : ℝ) (i : Fin n) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (z : g.Coordinates i) (σ : Channel.Field) :
    Fisher.curve (g.color i) (g.initialWeight X i u) (g.velocity X i) t z σ =
      Real.sqrt ((g.Y (Function.update u i t)).weight z.1.val / X) *
        Channel.signal z.1.val σ z.2 := by
  classical
  have hz := (mem_filter.mp z.1.property).1
  rw [Fisher.curve, Fisher.draw, Fisher.amplitude, initialWeight, velocity, color,
    g.motion.affine u hu i 0 (by simp) _ hz, g.motion.affine u hu i t ht _ hz]
  congr 2
  ring


theorem initial_nonneg (hx : 0 ≤ X) (i : Fin n) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    0 ≤ g.initialWeight X i u := by
  classical
  intro z
  exact div_nonneg (g.motion.bound _ (update_mem hu i (by simp : (0:ℝ) ∈ Set.Icc 0 1))
    _ (mem_filter.mp z.1.property).1).1 hx

theorem velocity_nonneg (hx : 0 ≤ X) (i : Fin n) : 0 ≤ g.velocity X i := by
  classical
  intro z
  exact div_nonneg (g.motion.sign _ (mem_filter.mp z.1.property).1 _) hx

theorem velocity_lower (hx : 0 ≤ X) (hδ : 0 < δ) (i : Fin n)
    (z : g.Coordinates i) (hz : z.1.val ∈ g.center i) :
    g.L / M / X ≤ g.velocity X i z := by
  obtain ⟨_, hb, _, _⟩ := g.zones hδ i
  obtain ⟨hl, ht⟩ := mem_sdiff.mp hz
  have hn : 0 ≤ g.low i := by linarith [g.left_le hδ i, (g.zones hδ i).1]
  have hlow := lt_of_not_ge (mt (g.mem z.1.val hn).mpr ht)
  have hup := (g.mem z.1.val (hn.trans hb)).mp hl
  exact div_le_div_of_nonneg_right (g.motion.lower i _ ⟨hlow, hup⟩).2 hx

variable {E : Type} [MeasurableSpace E]

theorem mask (hx : 0 ≤ X) (hδ : 0 < δ) (i : Fin n)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (μ : Channel.State)
    (π : ProbabilityMeasure E) (P : E → Channel.State)
    (hp : Measurable fun e => (P e).toMeasure)

    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hp⟩ : Kernel E Channel.Field) ∘ₘ π.toMeasure)
    {A : ℝ} (ha : 0 ≤ A) (w : g.Coordinates i → ℝ)
    (hw : ∀ z, w z ≤ A * (g.L / M / X))
    (hs : ∀ z, z.1.val ∉ g.center i → w z = 0) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (∑ z, w z *
      Fisher.extra μ π P (g.color i) (g.initialWeight X i u) (g.velocity X i) t z)) ≤
      ENNReal.ofReal (A * (2 * Fisher.increment μ π P (g.color i)
        (g.initialWeight X i u) (g.velocity X i))) := by
  apply Fisher.mask μ π P hp (g.color_continuous i) (g.initial_nonneg hx i hu)
    (g.velocity_nonneg hx i) hm ha
  intro z
  by_cases h : z.1.val ∈ g.center i
  · exact (hw z).trans (mul_le_mul_of_nonneg_left (g.velocity_lower hx hδ i z h) ha)
  rw [hs z h]
  exact mul_nonneg ha (g.velocity_nonneg hx i z)

end Problem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
