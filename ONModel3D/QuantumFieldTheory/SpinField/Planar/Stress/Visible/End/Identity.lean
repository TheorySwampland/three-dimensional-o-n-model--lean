module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Integral

/-! An arbitrary finite family of cutoffs can be paired before
the magnetic windows are smeared. This version retains the full
interior integral for a nonzero rigid charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space magnify continuous_magnify magnify_injective)
open Stress.Geometry

variable {ι κ : Type} {G : ScalarStressKernel 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {n : ℕ}
    {a : Block} {A : Table ι} {B : Table κ}

variable {τ : Type} [Fintype τ]

theorem Block.OnRing.collect (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (α : τ → Point 2 → ℝ) (V : τ → Space G Δ) (hα : ∀ i, Continuous (α i))
    (hs : ∀ i, tsupport (α i) ⊆ Table.ringRegion) :
    (∑ i, ∫ y, a.weight y * ∫ x, α i x * Expansion.measure G Δ a.l 32 x y (V i)) =
      ∫ y, a.weight y * ∫ x, ∑ i, α i x * Expansion.measure G Δ a.l 32 x y (V i) := by
  rw [← integral_finsetSum _ (fun i _ => ha.outer_integrable hc (hα i) (hs i) (V i))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  by_cases hy : y ∈ a.region
  · rw [integral_finsetSum _ (fun i _ =>
      ha.position_integrable hc (hα i) (hs i) hy (V i))]
  have he : a.weight y = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hy (support_weight ha.compact h))
  rw [he, zero_mul, zero_mul]

namespace Table

variable [Fintype ι] [Fintype κ] {μ : FieldLaw 2}

theorem integral_sum_finite (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (α : τ → Point 2 → ℝ)
    (V : τ → Space (magneticExtension K) Δ) (hα : ∀ i, Continuous (α i))
    (hs : ∀ i, tsupport (α i) ⊆ ringRegion) :
    (∫ x, ∑ i, α i x * finite (magneticExtension K) Δ r (V i) A B x 0) =
      ∑ k, (sources Δ r A B).coeff k * ∫ y, ((sources Δ r A B).term k).weight y *
        ∫ x, ∑ i, α i x * Expansion.measure (magneticExtension K) Δ
          ((sources Δ r A B).term k).l 32 x y (V i) := by
  rw [integral_finsetSum _ (fun i _ => finite_integrable hl ha hb hr (hα i) (hs i) (V i))]
  have he (i : τ) := integral_finite hl.conformal ha hb hr (hα i) (hs i) (V i)
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, (sources_onRing ha hb Δ hr k).collect hl.conformal α V hα hs]

theorem finite_sum_zero (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (α : τ → Point 2 → ℝ)
    (V : τ → Space (magneticExtension K) Δ) (hα : ∀ i, Continuous (α i))
    (hs : ∀ i, tsupport (α i) ⊆ ringRegion)
    (hz : ∀ k, ∀ y ∈ ((sources Δ r A B).term k).region,
      (∫ x, ∑ i, α i x * Expansion.measure (magneticExtension K) Δ
        ((sources Δ r A B).term k).l 32 x y (V i)) = 0) :
    (∫ x, ∑ i, α i x * finite (magneticExtension K) Δ r (V i) A B x 0) = 0 := by
  rw [integral_sum_finite hl ha hb hr α V hα hs]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine mul_eq_zero.mpr (.inr (integral_eq_zero_of_ae (.of_forall fun y => ?_)))
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ ((sources Δ r A B).term k).region
  · rw [hz k y hy, mul_zero]
  have he : ((sources Δ r A B).term k).weight y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (Block.support_weight
      (sources_onRing ha hb Δ hr k).compact h))
  rw [he, zero_mul]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
