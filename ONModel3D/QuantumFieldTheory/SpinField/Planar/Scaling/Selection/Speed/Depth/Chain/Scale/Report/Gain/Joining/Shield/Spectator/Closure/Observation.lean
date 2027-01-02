module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Determine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Control exterior observations by their paired integrals, without postulating joint measurability of the graph-dependent densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network Critical
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info record info_le)
open Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {O : Set (Point 2)} {I : Type} [MeasurableSpace I] {μ : FieldLaw 2}
    {Y Z Z' : Field 2 → ℝ} {L : N I} {v : I → Field 2 → ℝ} {B : ℝ}

structure Observation (O : Set (Point 2)) (Z : Field 2 → ℝ) : Prop where
  measurable : Measurable[info O] Z
  bounded : ∃ C : ℝ, ∀ x, |Z x| ≤ C

namespace Observation

theorem whole (h : Observation O Z) : Measurable Z :=
  h.measurable.mono (info_le O) le_rfl

theorem zero (O : Set (Point 2)) : Observation O 0 :=
  ⟨measurable_const,0,fun _ => (abs_zero (α := ℝ)).le⟩

theorem add (h : Observation O Z) (h' : Observation O Z') : Observation O (Z+Z') := by
  obtain ⟨C,hc⟩ := h.bounded
  obtain ⟨D,hd⟩ := h'.bounded
  exact ⟨h.measurable.add h'.measurable,C+D,
    fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem smul (h : Observation O Z) (c : ℝ) : Observation O (c • Z) := by
  obtain ⟨C,hc⟩ := h.bounded
  exact ⟨h.measurable.const_mul c,|c| * C,fun x =>
    (abs_mul c (Z x)).trans_le (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _))⟩

theorem square (h : Observation O Z) (μ : FieldLaw 2) : MemLp Z 2 μ.toMeasure := by
  obtain ⟨C,hc⟩ := h.bounded
  exact MemLp.of_bound h.whole.aestronglyMeasurable C
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc x))

theorem limit {u : ℕ → Field 2 → ℝ} (hu : ∀ n, Observation O (u n))
    (hb : ∀ n x, |u n x| ≤ B) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (Z x))) :
    Observation O Z := by
  let _ := info O
  exact ⟨measurable_of_tendsto_metrizable (fun n => (hu n).measurable)
    (tendsto_pi_nhds.mpr ht),B,fun x => le_of_tendsto (ht x).abs (.of_forall fun n => hb n x)⟩

end Observation

def pairing (μ : FieldLaw 2) (Y Z : Field 2 → ℝ) := ∫ x, Z x * Y x ∂μ.toMeasure

theorem pairing_add (hY : MemLp Y 2 μ.toMeasure)
    (h : Observation O Z) (h' : Observation O Z') :
    pairing μ Y (Z+Z') = pairing μ Y Z + pairing μ Y Z' := by
  simp only [pairing,Pi.add_apply,add_mul]
  exact integral_add ((h.square μ).integrable_mul hY) ((h'.square μ).integrable_mul hY)

theorem pairing_smul (μ : FieldLaw 2) (Y Z : Field 2 → ℝ) (c : ℝ) :
    pairing μ Y (c • Z) = c * pairing μ Y Z := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem pairing_limit (hY : MemLp Y 2 μ.toMeasure) {u : ℕ → Field 2 → ℝ}
    (hu : ∀ n, Observation O (u n)) (hb : ∀ n x, |u n x| ≤ B)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => pairing μ Y (u n)) atTop (𝓝 (pairing μ Y Z)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => B * |Y x|)
    (fun n => ((hu n).whole.aestronglyMeasurable.mul hY.aestronglyMeasurable))
    (((hY.integrable one_le_two).abs).const_mul B) ?_
    (.of_forall fun x => (ht x).mul_const _)
  intro n
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
