module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A full magnetic record recovers every bounded field reading in
mean. Compact windows distinguish the field, and each recorded test
has been recovered modulo the limiting null sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence

open Critical Filter MeasureTheory QFTInfra.Foundation
open Cell (read Row)
open Strong.Record (mean mean_mem)
open scoped Topology

variable {μ : FieldLaw 2} {b : ℕ → Cut} {Y : Field 2 → ℝ}

theorem observed (hy : Measurable Y) :
    Measurable[Strong.Magnetic.info Set.univ] Y := by
  obtain ⟨I,hI,he⟩ := Union.probes_full
  obtain ⟨q,hq,heq⟩ := Union.observe hI he hy
  rw [heq]
  let : MeasurableSpace (Field 2) := Strong.Magnetic.info Set.univ
  exact hq.comp (Measurable.of_eval fun i =>
    Strong.Magnetic.evaluate i.val.property.1 i.val.property.2)

theorem unit_difference {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a - b| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩

def error (μ : FieldLaw 2) (b : ℕ → Cut) (Y : Field 2 → ℝ) (j : ℕ) (ω : Field 2) : ℝ :=
  |Y ω - mean μ b j Y (read b j ω)|

theorem measurable_error (μ : FieldLaw 2) (b : ℕ → Cut) (hy : Measurable Y) (j : ℕ) :
    Measurable (error μ b Y j) := by
  unfold error
  simpa only [Real.norm_eq_abs,Function.comp_def,Pi.sub_apply] using
    (hy.sub ((measurable_of_finite (mean μ b j Y)).comp (Cell.measurable_read b j))).norm

theorem error_bound (μ : FieldLaw 2) (b : ℕ → Cut) (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (j : ℕ) (ω : Field 2) : ‖error μ b Y j ω‖ ≤ 1 := by
  rw [error,Real.norm_eq_abs,abs_abs]
  exact unit_difference (hY _) (mean_mem μ b j hY _)

theorem limit (hb : Generates Set.univ μ b) (hy : Measurable Y)
    (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun j => ∫ ω, error μ b Y j ω ∂μ.toMeasure) atTop (𝓝 0) := by
  have hi : Integrable Y μ.toMeasure :=
    Integrable.of_bound hy.aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_of_nonneg (hY ω).1).trans_le (hY ω).2)
  have h := Block.Magnetic.conditional hb hi
  rw [condExp_of_stronglyMeasurable (Strong.Magnetic.info_le Set.univ)
    (observed hy).stronglyMeasurable hi] at h
  have ht : ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun j => error μ b Y j ω) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [Strong.Record.tendsto_ae μ b hy hY,h] with ω hω he
    rw [← he] at hω
    simpa only [error,sub_self,abs_zero] using ((tendsto_const_nhds (x := Y ω)).sub hω).abs
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := error μ b Y) (f := fun _ => 0) (fun _ => 1)
    (fun j => (measurable_error μ b hy j).aestronglyMeasurable) (integrable_const _)
    (fun j => .of_forall (error_bound μ b hY j)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence
end
