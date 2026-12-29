module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Partial cell integrals of lattice magnetic words keep the physical
normalization and the support of the individual magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (continuous_spin)
open Infrared.Moving (sample word)
open Stress.Multiple.Expansion.Window (Block)
open Integral (leg tensor tensor_integral tensor_measurable leg_le)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def part (a z : Spacing) (A : Block) (D : Set (Config 2 A.n)) (σ : Ω) : ℝ :=
  (Real.sqrt 2 * z.val)^A.n * ∫ x in D, tensor a A.l A.f σ x

theorem part_univ {S : LatticeFamily} (hS : IsRawField S) {a : Spacing}
    (ha : a.val ≤ 1) (z : Spacing) (A : Block) :
    part a z A Set.univ = (sample hS a z (word A) : Ω → ℝ) := by
  funext σ
  rw [part,Measure.restrict_univ,mul_pow,mul_assoc,← tensor_integral hS ha z A.l A.f σ]
  change _ = ∏ i, (Real.sqrt 2 • (z.val • S a σ)) (componentTest (A.l i) (A.f i))
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

private theorem rounded_integrable (a : Spacing) (f : RealTest) :
    Integrable (fun x => f (Collision.rounded a x)) := by
  let C := (1+a.val)^4 * (2^4 * testSize f)
  have hi : Integrable (fun x : Point 2 => (1 + ‖x‖) ^ (-(4:ℝ))) :=
    integrable_one_add_norm (by simp [Point]; norm_num)
  have he (x : Point 2) : (1 + ‖x‖) ^ (-(4:ℝ)) = ((1 + ‖x‖)^4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  simp only [he] at hi
  refine (hi.mul_const C).mono'
    (f.continuous.measurable.comp (Collision.measurable_rounded a)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  let y := Collision.rounded a x
  change ‖f y‖ ≤ ((1+‖x‖)^4)⁻¹ * C
  have hxy : ‖x-y‖ ≤ a.val := by
    rw [norm_sub_rev,← dist_eq_norm]
    exact Collision.rounded_dist a x
  have hh : 1 + ‖x‖ ≤ (1+a.val) * (1+‖y‖) := by
    nlinarith only [norm_le_norm_sub_add x y,hxy,mul_nonneg a.property.le (norm_nonneg y)]
  have hs : (1+‖y‖)^4 * ‖f y‖ ≤ 2^4 * testSize f := by
    simpa [testSize] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f y
  rw [le_inv_mul_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem part_continuous (a z : Spacing) (A : Block) (D : Set (Config 2 A.n)) :
    Continuous (part a z A D) := by
  let g (i : Fin A.n) (x : Point 2) := |A.f i (Collision.rounded a x)|
  have hi : Integrable (fun x : Config 2 A.n => ∏ i, g i (x i)) :=
    Integrable.fintype_prod (f := g) (μ := fun _ => volume)
      (fun i => (rounded_integrable a (A.f i)).abs)
  apply Continuous.const_mul
  refine continuous_of_dominated (μ := volume.restrict D)
    (F := tensor a A.l A.f) (bound := fun x => ∏ i, g i (x i))
    (fun σ => ((tensor_measurable a A.l A.f).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun σ => ae_of_all _ fun x => ?_) hi.integrableOn (ae_of_all _ fun x => ?_)
  · simp only [tensor,norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => leg_le a (A.l i) (A.f i) _ _)
  · exact continuous_finsetProd _ fun i _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (A.l i)).continuous.comp (continuous_spin 2 _))

private theorem cell_mem (a : Spacing) {x : Point 2} (hx : ‖Collision.rounded a x‖ < 16) :
    Collision.cell a x ∈ box ⌊16/a.val⌋₊ := by
  have h : ‖Collision.cell a x‖ ≤ 16/a.val := by
    rw [Collision.rounded,norm_sample_site] at hx
    exact (le_div_iff₀ a.property).mpr (by simpa only [mul_comm a.val] using hx.le)
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  have hj := (norm_le_pi_norm (Collision.cell a x) j).trans h
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hj ⊢
  exact Nat.cast_le.mpr (Nat.le_floor hj)

theorem part_depends (a z : Spacing) (A : Block) (D : Set (Config 2 A.n))
    (hA : ∀ j y, y ∈ tsupport ⇑(A.f j) → ‖y‖ < 16) :
    DependsOn (part a z A D) (box ⌊16/a.val⌋₊ : Set Site) := by
  intro σ τ h
  apply congrArg ((Real.sqrt 2 * z.val)^A.n * ·)
  refine integral_congr_ae (ae_of_all _ fun x => Finset.prod_congr rfl fun j _ => ?_)
  by_cases hzero : A.f j (Collision.rounded a (x j)) = 0
  · simp only [leg,hzero,zero_mul]
  rw [leg,leg,h _ (cell_mem a (hA j _ (subset_tsupport _ hzero)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
