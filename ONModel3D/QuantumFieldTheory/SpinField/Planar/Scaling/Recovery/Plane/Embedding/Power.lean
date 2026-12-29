module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded real reading and its pointwise square are realized on
the same spin plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Filter MeasureTheory Strong
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Separation.Transfer (Square)
open NonGaussian (betaChi)
open scoped Topology

private theorem quadratic {u v C : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C) :
    (u^2 - v^2)^2 ≤ (2*C)^2 * (u-v)^2 := by
  rw [sq_sub_sq,mul_pow]
  have he := (abs_add_le u v).trans ((add_le_add hu hv).trans_eq (two_mul C).symm)
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (he.trans (le_abs_self _))) (sq_nonneg _)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

private theorem power_error {W Z : ℕ → Ξ → ℝ} {x y : Ξ → ℝ} {C : ℝ}
    (hw : Square ρ W x) (hz : Square ρ Z y)
    (hy : y =ᵐ[ρ] fun ξ => (x ξ)^2)
    (hC : ∀ᵐ ξ ∂ρ, |x ξ| ≤ C) (hW : ∀ n ξ, |W n ξ| ≤ C) :
    Tendsto (fun n => ∫ ξ, ((W n ξ)^2 - Z n ξ)^2 ∂ρ) atTop (𝓝 0) := by
  have ht := (hw.limit.const_mul (2*(2*C)^2)).add (hz.limit.const_mul 2)
  rw [mul_zero,mul_zero,zero_add] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have ha := ((hw.varying n).sub hw.fixed).integrable_sq.const_mul (2*(2*C)^2)
  have hb := ((hz.varying n).sub hz.fixed).integrable_sq.const_mul 2
  have hi : MemLp (fun ξ => (W n ξ)^2) 2 ρ :=
    MemLp.of_bound ((hw.varying n).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable (C^2)
      (.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((hW n ξ).trans (le_abs_self _)))
  simp only [Pi.sub_apply] at ha hb
  rw [← integral_const_mul,← integral_const_mul,← integral_add ha hb]
  refine integral_mono_ae (hi.sub (hz.varying n)).integrable_sq (ha.add hb) ?_
  filter_upwards [hC,hy] with ξ hξ he
  simp only [he]
  linarith only [quadratic (hW n ξ) hξ,
    sq_nonneg ((W n ξ)^2 - (x ξ)^2 + (Z n ξ - (x ξ)^2))]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem lattice_sq {h h₂ : Lp ℝ 2 μ.toMeasure}
    (hh₂ : h₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    {C : ℝ} (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ C) (he : ⇑h₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2)
    {W : ℕ → SpinConfiguration 2 → ℝ} (hw : ∀ n, Measurable[face] (W n))
    (hW : ∀ n σ, |W n σ| ≤ C)
    (hc : Square ρ (fun n => W n ∘ π n) (⇑h ∘ G)) :
    Tendsto (fun n => ∫ σ, ‖(((W n σ)^2 : ℝ) : ℂ) - ((lattice r (realVector h₂ hh₂)).val n).val σ‖^2
      ∂ν.toMeasure) atTop (𝓝 0) := by
  have hb₂ : ∀ᵐ ω ∂μ.toMeasure, |h₂ ω| ≤ C^2 := by
    filter_upwards [hb,he] with ω hω hω'
    rw [hω',abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (hω.trans (le_abs_self _))
  obtain ⟨Z,hz,hZ,hze,ht⟩ := lattice_real r hν hS ha hl hn h₂ hh₂ (sq_nonneg C) hb₂
  have hlim := power_error hc ht (r.field.quasiMeasurePreserving.ae_eq_comp he)
    (r.field.quasiMeasurePreserving.ae hb) (fun n _ => hW n _)
  refine hlim.congr fun n => ?_
  let D := fun σ => ((W n σ)^2 - Z n σ)^2
  have hd : Measurable D := (((hw n).mono face_le le_rfl).pow_const 2 |>.sub
    ((hz n).mono face_le le_rfl)).pow_const 2
  have hmap : (∫ ξ, D (π n ξ) ∂ρ) = ∫ σ, D σ ∂ν.toMeasure := by
    rw [← (r.mesh n).map_eq,integral_map (r.mesh n).measurable.aemeasurable
      hd.aestronglyMeasurable]
  refine hmap.trans (integral_congr_ae ?_)
  filter_upwards [hze n] with σ hσ
  rw [← hσ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
