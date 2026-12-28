module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Instantaneous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Density

/-! Under homogeneity on separated windows the discrepancy of the
two-point scaling law is a multiple of the diagonal trace. The factor
relating the discrepancies of two probes is independent of the dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian MeasureTheory
open FirstZero.Ball (RealWord)
open Separate (FromMesh read)
open Equator.Orbit
open Equator.Law (word_act read_act)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

def discrepancy (μ : FieldLaw 2) (Δ : ℝ) (q : RealTest) (r : Spacing) : ℝ :=
  variance μ (Dilation.probe r q) - (r.val ^ (Δ - 3)) ^ 2 * variance μ q

private theorem fromMesh_smul {M : MomentFamily 2} (hM : FromMesh M) (c : Spacing) :
    FromMesh (fun n l => (c.val : ℂ) ^ n • M n l) := by
  obtain ⟨ρ, a, T, b, hi, ha, hj, rfl⟩ := hM
  refine ⟨ρ, a, T, ⟨c.val * b.val, mul_pos c.property b.property⟩, hi, ha, hj, ?_⟩
  funext n l
  simp only [Complex.ofReal_mul, mul_pow, smul_smul]

theorem discrepancy_trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    (hw : ∀ (r : Spacing) (i : Separate.Test), RealWord μ i.l (Dilation.probe r ∘ i.f) =
      (r.val ^ (Δ - 3)) ^ i.n * read i μ) (q : RealTest) (r : Spacing) :
    (∫ x, p x ^ 2) * discrepancy μ Δ q r = (∫ x, q x ^ 2) * discrepancy μ Δ p r := by
  let d := deviation p (pullLaw r μ)
  have hd : 0 < d := deviation_pull_pos hp (cluster_unit hν hS hp hμ).1 r
  let c : Spacing := ⟨d⁻¹ * r.val ^ (Δ - 3),
    mul_pos (inv_pos.mpr hd) (Real.rpow_pos_of_pos r.property _)⟩
  obtain ⟨M, hm, hM⟩ := Separate.exists_fromMesh hν hS hp hμ
  obtain ⟨N, hn, hN⟩ := Separate.exists_fromMesh hν hS hp (act_mem hν hS hp hμ r)
  obtain ⟨P, W, hP⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hμ
  obtain rfl := hm.unique hP.1
  have he (i) : read i (act p r μ) = read i (μ.map (fun ω => c.val • ω)) := by
    rw [read_act, hw]
    simp only [Separate.read, RealWord, mixedMoment_map_smul, c, mul_pow, mul_assoc]
    rfl
  have h := variance_trace hn (reconstructs_smul hP c).1 hN (fromMesh_smul hM c) he p q
  have hv (u : RealTest) : variance (act p r μ) u - variance (μ.map (fun ω => c.val • ω)) u =
      d⁻¹ ^ 2 * discrepancy μ Δ u r := by
    rw [variance, word_act]
    simp only [discrepancy, variance, RealWord, mixedMoment_map_smul, c, mul_pow, mul_sub, mul_assoc]
    rfl
  rw [hv, hv, mul_left_comm (∫ x, p x ^ 2), mul_left_comm (∫ x, q x ^ 2)] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hd.ne')) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
