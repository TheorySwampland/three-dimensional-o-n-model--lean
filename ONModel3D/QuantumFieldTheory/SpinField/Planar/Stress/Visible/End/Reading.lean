module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Density

/-! Original-coordinate formula for the exact finite end. A scalar
cutoff in the annulus may be integrated first, term by term. Each
exchange is justified by an absolutely integrable joint density. -/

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

variable {α : Point 2 → ℝ}

namespace Block.OnRing

theorem inner_integrable (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hα : Continuous α) (hs : tsupport α ⊆ Table.ringRegion) (v : Space G Δ) :
    Integrable (fun x => α x *
      ∫ y, a.weight y * Expansion.measure G Δ a.l 32 x y v) := by
  have h := (ha.joint_integrable hc hα hs v).integral_prod_left
  simpa only [integral_const_mul] using h

theorem outer_integrable (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hα : Continuous α) (hs : tsupport α ⊆ Table.ringRegion) (v : Space G Δ) :
    Integrable (fun y => a.weight y *
      ∫ x, α x * Expansion.measure G Δ a.l 32 x y v) := by
  have h := (ha.joint_integrable hc hα hs v).integral_prod_right
  simpa only [mul_left_comm (α _) (a.weight _), integral_const_mul] using h

theorem exchange (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hα : Continuous α) (hs : tsupport α ⊆ Table.ringRegion) (v : Space G Δ) :
    (∫ x, α x * ∫ y, a.weight y * Expansion.measure G Δ a.l 32 x y v) =
      ∫ y, a.weight y * ∫ x, α x * Expansion.measure G Δ a.l 32 x y v := by
  have h := ha.joint_integrable hc hα hs v
  refine Eq.trans ?_ (((integral_prod _ h).symm.trans (integral_prod_symm _ h)).trans ?_)
  · exact integral_congr_ae (.of_forall fun x => (integral_const_mul _ _).symm)
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mul_left_comm (α _) (a.weight _), integral_const_mul]

end Block.OnRing

namespace Table

variable [Fintype ι] [Fintype κ]

theorem finite_eq (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion)
    (v : Space (magneticExtension K) Δ) :
    finite (magneticExtension K) Δ r v A B x 0 =
      ∑ k, (sources Δ r A B).coeff k *
        ∫ y, ((sources Δ r A B).term k).weight y *
          Expansion.measure (magneticExtension K) Δ ((sources Δ r A B).term k).l 32 x y v := by
  rw [finite, vector, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left]
  have ho := ha.outer hb Δ hr (ringRegion_separated hx) k
  have he : Shear.Net.Window.Exterior
      (((sources Δ r A B).term k).place Δ enlarge (-(enlarge.val • x))) :=
    ⟨ho.compact, fun i _ hi => ho.subset i hi, ho.separate⟩
  exact congrArg ((sources Δ r A B).coeff k * ·)
    (Block.chart hc _ enlarge x he v)

theorem integral_finite (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32) (hα : Continuous α)
    (hs : tsupport α ⊆ ringRegion) (v : Space (magneticExtension K) Δ) :
    (∫ x, α x * finite (magneticExtension K) Δ r v A B x 0) =
      ∑ k, (sources Δ r A B).coeff k * ∫ y, ((sources Δ r A B).term k).weight y *
        ∫ x, α x * Expansion.measure (magneticExtension K) Δ
          ((sources Δ r A B).term k).l 32 x y v := by
  let D := sources Δ r A B
  let F (k : ι × κ) (x : Point 2) := α x * ∫ y, (D.term k).weight y *
    Expansion.measure (magneticExtension K) Δ (D.term k).l 32 x y v
  have he (x : Point 2) :
      α x * finite (magneticExtension K) Δ r v A B x 0 = ∑ k, D.coeff k * F k x := by
    by_cases hx : x ∈ ringRegion
    · rw [finite_eq hc ha hb hr hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    have hz : α x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp only [F, hz, zero_mul, mul_zero, Finset.sum_const_zero]
  have hi (k : ι × κ) : Integrable (F k) :=
    (sources_onRing ha hb Δ hr k).inner_integrable hc hα hs v
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  exact congrArg (D.coeff k * ·) ((sources_onRing ha hb Δ hr k).exchange hc hα hs v)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
