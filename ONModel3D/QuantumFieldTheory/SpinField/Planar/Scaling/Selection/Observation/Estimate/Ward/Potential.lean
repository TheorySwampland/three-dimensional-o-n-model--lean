module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Work

/-! # Common and relative potentials for a colliding reference pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Discrete.Cover (Layout box_le)

variable {n m H H₀ M : ℕ} {x : Fin 2 → Site}

/-- Move the two marks together at the large radius. The velocity on
the clipped radius then only carries their difference. -/
def pairPotential (a : Spacing) (H₀ H : ℕ) (x : Fin 2 → Site) : Difference.Tensor :=
  if dist (x 1) (x 0) ≤ (H₀:ℝ)/2 then
    fun i j y => potential a H₀ (x 0) i j y +
      ∑ k, potential a H (x k - x 0) i j (y - x 0)
  else fun i j y => ∑ k, potential a H (x k) i j y

theorem curl_add (A B : Difference.Tensor) (i : Fin 3) (y : Site) :
    curl (fun j k z => A j k z + B j k z) i y = curl A i y + curl B i y := by
  unfold curl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [delta]
  abel

theorem curl_sum (A : Fin n → Difference.Tensor) (i : Fin 3) (y : Site) :
    curl (fun j k z => ∑ r, A r j k z) i y = ∑ r, curl (A r) i y := by
  unfold curl
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp only [delta,Finset.sum_sub_distrib]

theorem curl_translate (A : Difference.Tensor) (z : Site) (i : Fin 3) (y : Site) :
    curl (fun j k u => A j k (u-z)) i y = curl A i (y-z) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [delta]
  rw [show y + Difference.step j - z = y - z + Difference.step j by abel,
    show y - Difference.step j - z = y - z - Difference.step j by abel]

theorem pair_curl_eq (a : Spacing) (H₀ H : ℕ) (x : Fin 2 → Site) (j : Fin 3) (y : Site) :
    curl (pairPotential a H₀ H x) j y =
      if dist (x 1) (x 0) ≤ (H₀:ℝ)/2 then
        localFlow a H₀ (x 0) j y + flow a H (fun i => x i - x 0) j (y - x 0)
      else flow a H x j y := by
  rw [pairPotential]
  split
  · rw [curl_add (potential a H₀ (x 0)) (fun i j y =>
      ∑ k, potential a H (x k - x 0) i j (y - x 0))]
    rw [curl_translate (fun i j y => ∑ k, potential a H (x k - x 0) i j y)]
    rw [curl_sum (fun k => potential a H (x k - x 0))]
    rfl
  rw [curl_sum (fun k => potential a H (x k))]
  rfl

theorem pairPotential_support (a : Spacing) (h : Layout m H M x)
    (ho : 8*H₀ ≤ M) (y : Site) (hy : y ∉ box M) (i j : Fin 3) :
    pairPotential a H₀ H x i j y = 0 := by
  rw [pairPotential]
  split
  · have hh {R : ℕ} (hr : 8*R ≤ M) (k : Fin 2) : y - x k ∉ box (2*(R+2)) := by
      have he : 2*(R+2) + M/4 ≤ M := by have := h.outer; have := h.wide; omega
      intro hz
      exact hy (box_le he (by simpa only [sub_add_cancel] using
        Construction.Displacement.add_mem hz (h.center k)))
    change potential a H₀ (x 0) i j y +
      ∑ k, potential a H (x k - x 0) i j (y - x 0) = 0
    rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H₀+2) (hh ho 0),
      zero_mul,mul_zero,zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [potential,Contact.flux,sub_sub_sub_cancel_right,
      Contact.cut_zero (by omega : 0 < H+2) (hh h.outer k),zero_mul,mul_zero]
  exact Finset.sum_eq_zero fun k _ => potential_support a h k y hy i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
