module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity.Shift

/-! # The measured translation is close to the averaged lattice drift -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid kernel_zero signal_eq)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

theorem velocity {ν : Mesh.Grid.Law} {m n : ℕ} {h δ K E D : ℝ}
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (x : Fin m → Site)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hx : ∀ i j, |Detector.point (mesh n) (x i) j| ≤ δ)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K)
    (he : ∀ j, ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤ E)
    (hd : ∀ v : Fin m → Site, (∀ i, v i ∈ wide n h) → |spinMoment ν l (x+v)| ≤ D) :
    let y := Detector.point (mesh n) ∘ x
    |(∑ i, ∫ σ, External.variation z (mesh n) h y l y i σ ∂ν.toMeasure) -
      (z (mesh n)).val ^ m * drift ν l x n h| ≤
      m * 3 * δ * (z (mesh n)).val ^ m * E * K^(m-1) * D := by
  intro y
  have hz : 0 ≤ (z (mesh n)).val ^ m := pow_nonneg (z (mesh n)).property.le m
  have hb : 0 ≤ E * K^(m-1) * D := by positivity
  let F (f : Site → ℝ) (i : Fin m) := ∑ v ∈ Velocity.region m n h, Velocity.slot f n h i v * spinMoment ν l (x+v)
  have hv : (∑ i, ∫ σ, External.variation z (mesh n) h y l y i σ ∂ν.toMeasure) =
      ∑ i, ∑ j, (z (mesh n)).val ^ m *
        (Detector.point (mesh n) (x i) j * F (moving n h j) i) := by
    refine Finset.sum_congr rfl fun i _ => (Velocity.variation_eq z hn hh hℓ l x i).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F,mul_assoc,← Finset.mul_sum]
    exact mul_left_comm ..
  rw [hv,Velocity.drift_eq hn hh hℓ]
  simp only [Finset.mul_sum (s := Finset.univ),← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin 3, (z (mesh n)).val ^ m * (δ * (E * K^(m-1) * D)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hx i j)
        (Velocity.slot_error hn hh hℓ hE hD l x hk i j (he j) hd) (abs_nonneg _) hδ) hz
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
