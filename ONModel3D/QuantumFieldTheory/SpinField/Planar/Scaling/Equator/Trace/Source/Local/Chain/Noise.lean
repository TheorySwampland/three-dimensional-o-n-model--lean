module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Cost

/-! Uniform moments at each noisy output. The bound is independent of
the number of other reports, as required when appending finitely
many magnetic probes to a large table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {h a B : ℝ}

def noiseCost (d : ℕ) : ℝ := ∫ x : ℝ, |x| ^ d ∂gaussianReal 0 1

def outputCost (a B : ℝ) (d : ℕ) : ℝ :=
  2 ^ (d - 1) * (momentCost a B d + noiseCost d)

theorem noise_eq (u : I × Fin 2) (d : ℕ) :
    (∫ ξ : I × Fin 2 → ℝ, |ξ u| ^ d ∂Grid.noise I) = noiseCost d := by
  have hp : MeasurePreserving (fun ξ : I × Fin 2 → ℝ => ξ u)
      (Grid.noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) u
  have he := integral_map hp.aemeasurable (f := fun x => |x| ^ d)
    ((measurable_id.abs.pow_const d).aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.symm

theorem output_moment (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (u : I × Fin 2) (d : ℕ) :
    MeanAbs (joint ν I).toMeasure (fun p => |output T.signal p u| ^ d) (outputCost a B d) := by
  have hi := (Chain.Detector.lift_output
    (fun j => (ht.signal j).window ha hB) u).moment d
  obtain ⟨hs, he⟩ := (ht.signal u).abs_moment ha hB d
  have hn : Integrable (fun ξ : I × Fin 2 → ℝ => |ξ u| ^ d) (Grid.noise I) :=
    (Chain.Detector.noise_window u).moment d
  have hh := ((hs.comp_fst (Grid.noise I)).add (hn.comp_snd ν.toMeasure)).const_mul
    ((2 : ℝ) ^ (d - 1))
  refine ⟨hi, ?_⟩
  simp only [abs_pow, abs_abs]
  refine (integral_mono hi hh fun p =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) d).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) d)).trans ?_
  rw [show (joint ν I).toMeasure = ν.toMeasure.prod (Grid.noise I) from rfl,
    integral_const_mul, integral_add' (hs.comp_fst (Grid.noise I)) (hn.comp_snd ν.toMeasure),
    integral_fun_fst (fun ω => |T.signal u ω| ^ d),
    integral_fun_snd (fun ξ : I × Fin 2 → ℝ => |ξ u| ^ d),
    probReal_univ, probReal_univ, one_smul, one_smul,
    noise_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
