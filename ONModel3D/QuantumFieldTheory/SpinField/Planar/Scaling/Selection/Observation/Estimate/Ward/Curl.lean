module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Flow

/-! # The work of a compact lattice curl -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace

variable {D : Finset Site} {n : ℕ}
    (A : Difference.Tensor) (F : Fin 3 → Site → ℝ)

def curl (A : Difference.Tensor) (i : Fin 3) (y : Site) :=
  ∑ j, (delta j (A i j) y - delta j (A j i) y)

theorem solenoidal (y : Site) : Difference.divergence (curl A) y = 0 := by
  have he (i) : delta i (curl A i) y =
      ∑ j, (delta i (delta j (A i j)) y - delta j (delta i (A j i)) y) := by
    rw [delta,curl,curl,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Difference.commute j i]
    simp only [delta]
    abel
  simp only [Difference.divergence,he,Finset.sum_sub_distrib]
  conv_lhs => lhs; rw [Finset.sum_comm]
  exact sub_self _

theorem flow_solenoidal (a : Spacing) (H : ℕ) (x : Fin n → Site) (y : Site) :
    Difference.divergence (flow a H x) y = 0 := by
  have he (i) : delta i (flow a H x i) y =
      ∑ r, delta i (curl (potential a H (x r)) i) y := by
    simp only [delta,flow,localFlow,curl,Finset.sum_sub_distrib]
  rw [Difference.divergence]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ => solenoidal _ _

theorem parts (h : ∀ y ∉ D, ∀ i j, A i j y = 0) (i j k : Fin 3) (v : Site → ℝ) :
    ∑ y ∈ thicken D, delta k (A i j) y * v y =
      -∑ y ∈ D, A i j y * delta k v y := by
  have he : Difference.restrict D (A i j) = A i j := by
    funext y
    by_cases hy : y ∈ D
    · simp [Difference.restrict,hy]
    simp [Difference.restrict,hy,h y hy]
  simpa only [he] using Difference.adjoint D k (A i j) v

theorem pair_curl (h : ∀ y ∉ D, ∀ i j, A i j y = 0) :
    pair (thicken D) F (curl A) =
      ∑ i, ∑ j, ∑ z ∈ D, A i j z * pair (frame i j z) F (loop i j z) := by
  let R (i j : Fin 3) := ∑ z ∈ D, A i j z * delta i (F j) z
  let S (i j : Fin 3) := ∑ z ∈ D, A i j z * delta j (F i) z
  have he (i) : ∑ y ∈ thicken D, curl A i y * F i y =
      ∑ j, (R j i - S i j) := by
    simp only [curl,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul,Finset.sum_sub_distrib,parts A h]
    dsimp only [R,S]
    abel
  rw [pair,Finset.sum_comm]
  simp_rw [he]
  have hh : ∑ i, ∑ j, R j i = ∑ i, ∑ j, R i j := Finset.sum_comm
  simp only [Difference.curl,mul_sub,Finset.sum_sub_distrib]
  rw [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
