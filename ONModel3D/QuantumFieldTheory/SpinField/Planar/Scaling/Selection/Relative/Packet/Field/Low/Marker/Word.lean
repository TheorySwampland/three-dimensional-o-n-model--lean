module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Moment
import Mathlib.Tactic.NormNum

/-! The translated product is the zero-frequency limit in the
normalized field law, using only integrability of doubled words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Filter Reference Stress Meet.Reading
open Recovery.Letter
open Equator.Rigid (normalizedLaw)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

open Observation (word)

def magnetic (ψ : RealTest) (l : Fin n → Fin 2) (i : Fin n → Site) (ω : Field 2) :=
  ∏ k, (ω.comp (Reference.translate (i k))) (componentTest (l k) ψ)

def probes (ψ : RealTest) (l : Fin n → Fin 2) (i : Fin n → Site) :=
  List.ofFn fun k => Reference.translate (i k) (componentTest (l k) ψ)

theorem magnetic_eq (ψ : RealTest) (l : Fin n → Fin 2) (i : Fin n → Site) :
    magnetic ψ l i = word 0 (probes ψ l i) := by
  funext ω
  rw [Observation.plain, probes, List.map_ofFn, List.prod_ofFn]
  rfl

theorem norm_square {f : Field 2 → ℝ} {μ : Measure (Field 2)}
    (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf,Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_two]

theorem low_frequency (s : Radial.System Q Δ) (u : List (SpinTest 2)) :
    Tendsto (fun ξ => lpNorm (word ξ u - word 0 u) 2 (normalizedLaw Q).toMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (Observation.square s.regular.products u).sqrt
  rw [Real.sqrt_zero] at h
  refine tendsto_nhdsWithin_of_tendsto_nhds (h.congr fun ξ => ?_)
  exact (norm_square ((Reference.Observation.continuous_word ξ u).sub
    (Reference.Observation.continuous_word 0 u)).aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
