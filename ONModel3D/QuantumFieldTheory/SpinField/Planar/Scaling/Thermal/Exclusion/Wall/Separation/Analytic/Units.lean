module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Law

/-! One physical row is used at all apertures. The cubic factor
belongs to each inserted stress, while the reciprocal volume in
the local shell removes the factor on the fresh stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction_smul)
open Stress.Fixed.Shell (mirror_smul)
open Stress.Fixed.Construction.Displacement (central)
open QFTInfra.LatticeMaximalCorrelation (shift_smul)
open CenterGap (precise)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {T : Fin 3 → ι → Probe}
    {X : ι → Probe} {r C : ℝ}

def rescale (r : ℝ) (T : Fin 3 → ι → Probe) (j : Fin 3) (i : ι) : Probe :=
  r^3 • T j i

theorem rescale_widths (hr : 0 < r) (h : ∀ j, Widths l N 3 C (T j)) :
    ∀ j, Widths l N 3 (r^3*C) (rescale r T j) := by
  intro j s hs hu
  filter_upwards [h j s hs hu] with i hi
  refine ⟨hi.1.smul _,fun _ _ he => congrArg (r^3 * ·) (hi.2.1 he),?_⟩
  rw [rescale,prediction_smul,abs_of_pos (by positivity : 0 < r^3),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi.2.2 (by positivity)

theorem derivative_scale (j : Fin 3) (u : ℝ) (Y : Probe) :
    central j (u • Y) = u • central j Y := by
  simp only [central,shift_smul,← smul_sub,smul_comm _ u]

theorem row_scale (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe) (i : ι) :
    centralRow N (rescale r T) i = r^3 • centralRow N T i := by
  simp only [centralRow,rescale,derivative_scale,← Finset.smul_sum]
  rw [smul_comm]

theorem shell_scale (hr : 0 < r) (N : ι → ℕ) (T : Fin 3 → ι → Probe)
    (Y : ι → Probe) (q : ℝ) (f : Point 2 → ℝ) (i : ι) :
    localAction N r (rescale r T) Y q f i = localAction N 1 T Y q f i := by
  unfold localAction
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rescale,shift_smul,mul_smul_comm,smul_smul]
  congr 1
  field_simp

theorem shell_linear (u : ℝ) (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe)
    (Y : ι → Probe) (q : ℝ) (f : Point 2 → ℝ) (i : ι) :
    localAction N r T (fun a => u • Y a) q f i = u • localAction N r T Y q f i := by
  unfold localAction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc,smul_comm u]

theorem LocalStep.scale (hr : 0 < r) (h : LocalStep l N 1 T X) :
    LocalStep l N r (rescale r T) X := by
  unfold LocalStep
  simp_rw [shell_scale hr]
  exact h

theorem LocalStep.linear (h : LocalStep l N r T X) (u : ℝ) :
    LocalStep l N r T (fun i => u • X i) := by
  obtain ⟨L,hL,hf⟩ := h
  refine ⟨L,hL,fun q hq hu => ?_⟩
  obtain ⟨f,hg,he⟩ := hf q hq hu
  refine ⟨f,hg,?_⟩
  have hm := he.const_mul |u|
  rw [mul_zero] at hm
  refine hm.congr fun i => ?_
  rw [shell_linear,precise,precise,derivative_scale,smul_comm _ u,← smul_sub,prediction_smul]

theorem Law.scale (h : Law l N 1 T X) (hr : 0 < r) : Law l N r (rescale r T) X := by
  refine ⟨h.point.scale hr,fun j => ((h.stress j).scale hr).linear (r^3),?_⟩
  intro δ hδ hδ'
  have he := (h.conserved δ hδ hδ').const_mul |r^3|
  rw [mul_zero] at he
  exact he.congr fun i => by rw [row_scale,mirror_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
