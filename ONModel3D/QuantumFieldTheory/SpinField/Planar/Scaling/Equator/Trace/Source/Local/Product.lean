module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Packet

/-! Factor a finite spin table one magnetic slot at a time. The
outer spin observable stays inside the same integral throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate.Discrete (moment)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {n : ℕ} (B : Finset Site) (W : Fin n → Site → ℝ) (l : Fin n → Fin 2)

def leg (i : Fin n) (σ : SpinConfiguration 2) : ℝ :=
  ∑ y ∈ B, W i y * (σ y).val (l i)

def packet (σ : SpinConfiguration 2) := ∏ i, leg B W l i σ

theorem packet_expand (σ : SpinConfiguration 2) :
    packet B W l σ =
      ∑ z : Fin n → ↥B, mass W (tupleEmbedding n B z) *
        ∏ i, (σ (tupleEmbedding n B z i)).val (l i) := by
  have he (i : Fin n) : leg B W l i σ =
      ∑ y : ↥B, W i y.val * (σ y.val).val (l i) :=
    (Finset.sum_coe_sort B (fun y => W i y * (σ y).val (l i))).symm
  simp only [packet, he, Fintype.prod_sum, Finset.prod_mul_distrib, mass]
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem smear_moment (hν : IsFreeBoundaryState betaChi ν)
    {X : Observable} (hX : Integrable X ν.toMeasure) (y : Site) :
    smear B W (fun x => moment ν l x X y) =
      ∫ σ, move y X σ * packet B W l σ ∂ν.toMeasure := by
  let P (z : Fin n → ↥B) (σ : SpinConfiguration 2) :=
    move y X σ * ∏ i, (σ (tupleEmbedding n B z i)).val (l i)
  have hi (z : Fin n → ↥B) : Integrable (P z) ν.toMeasure :=
    Selection.Observation.Estimate.Discrete.moment_integrable l _ hν hX y
  have he (σ : SpinConfiguration 2) : move y X σ * packet B W l σ =
      ∑ z : Fin n → ↥B, mass W (tupleEmbedding n B z) * P z σ := by
    rw [packet_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => (hi z).const_mul _)]
  simp only [smear, moment, P, integral_const_mul]

theorem moved (d : Fin n → Site) :
    smear B W (fun x => spinMoment ν l (x + d)) =
      ∫ σ, ∏ i, ∑ y ∈ B, W i y * (σ (y + d i)).val (l i) ∂ν.toMeasure := by
  let P (z : Fin n → ↥B) (σ : SpinConfiguration 2) :=
    ∏ i, (σ ((tupleEmbedding n B z + d) i)).val (l i)
  have hi (z : Fin n → ↥B) : Integrable (P z) ν.toMeasure :=
    (continuous_spinProduct (N := 2) l _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      (∏ i, ∑ y ∈ B, W i y * (σ (y + d i)).val (l i)) =
        ∑ z : Fin n → ↥B, mass W (tupleEmbedding n B z) * P z σ := by
    have hs (i : Fin n) : ∑ y ∈ B, W i y * (σ (y + d i)).val (l i) =
        ∑ y : ↥B, W i y.val * (σ (y.val + d i)).val (l i) :=
      (Finset.sum_coe_sort B (fun y => W i y * (σ (y + d i)).val (l i))).symm
    simp only [hs, Fintype.prod_sum, Finset.prod_mul_distrib, mass, P]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => (hi z).const_mul _)]
  simp only [smear, spinMoment, P, integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
