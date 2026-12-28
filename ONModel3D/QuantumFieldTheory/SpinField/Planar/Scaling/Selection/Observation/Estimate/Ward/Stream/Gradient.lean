module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Strain

/-! # No cutoff or cell normalization survives in the strain pairing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology

variable {F : Difference.Tensor}

open Discrete (moment moment_sum moment_smul tensor Window Raw)
open Construction.Displacement (step_mem negative_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
    {l : Fin n → Fin 2} {B : ℝ} {W : Window n}

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (U : Raw) (l : Fin n → Fin 2) (x : Fin n → Site) (M : ℕ) (A : Stokes.Potential) :=
  ∑ y ∈ box M, moment ν l x (fun ω =>
    contraction (Stress.strain (Stokes.velocity A) (point a y)) (U ω)) y

theorem inactive (hf : ∀ y ∉ box (M-2), ∀ j, W.v x j y = 0)
    (hM : 0 < M) (hy : y ∉ box M) (i j : Fin 3) :
    diff a i (W.v x j) y = 0 := by
  have he : M-2+1 ≤ M := by omega
  have hu : y + axisStep i ∉ box (M-2) := fun hz => hy
    (box_le he (by simpa only [add_neg_cancel_right] using
      Construction.Displacement.add_mem hz (negative_mem i)))
  have hl : y - axisStep i ∉ box (M-2) := fun hz => hy
    (box_le he (by simpa only [sub_add_cancel] using
      Construction.Displacement.add_mem hz (step_mem i)))
  rw [diff,hf _ hu,hf _ hl,sub_zero,mul_zero]

theorem cell (hr : Rigid a W x (thicken (box M))) (l : Fin n → Fin 2) (U : Raw) (y : Site) :
    a.val ^ 3 * (W.χ x y * ∑ j, ∑ i, diff a i (W.v x j) y *
      moment ν l x (tensor a U i j) y) =
      ∑ j, ∑ i, diff a i (W.v x j) y * correlation ν U l x i j y := by
  by_cases h : W.χ x y = 1
  · simp only [h,one_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have ha : 0 < a.val := a.property
    rw [tensor,moment_smul,correlation]
    field_simp
  have he (i j) : diff a i (W.v x j) y = 0 := by
    change a.val⁻¹ / 2 * delta i (W.v x j) y = 0
    rw [hr.flat y h,mul_zero]
  simp only [he,zero_mul,Finset.sum_const_zero,mul_zero]

theorem gradient (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hs : ∀ ω, (U ω).IsSymm)
    (l : Fin n → Fin 2) (hM : 0 < M) (hr : Rigid a W x (thicken (box M)))
    (hf : ∀ y ∉ box (M-2), ∀ j, W.v x j y = 0) (hv : W.v x = curl F) :
    Tail.gradient ν a U l W x = reading ν a U l x M (extend a M F) := by
  rw [Tail.gradient_eq,← tsum_mul_left,tsum_congr (cell hr l U),tsum_eq_sum (s := box M)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [hv]
    exact (moment_strain hν hU hs a l x F hy).symm
  intro y hy
  simp only [inactive hf hM hy,zero_mul,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
