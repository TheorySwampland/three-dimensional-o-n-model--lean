module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Curl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Geometry

/-! # The signed circulation formula at every admissible lattice tuple -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Discrete (Window)
open Discrete.Cover (Layout cut box_le)
open Equator.Trace

variable {m H M : ℕ} {W : Window n}

theorem rigid (h : Layout m H M x) (hc : W.χ x = cut m M x) (hv : W.v x = flow a H x) :
    Rigid a W x (thicken (box M)) where
  marked i := Difference.subset_thicken _ (box_le (Nat.div_le_self M 4) (h.center i))
  support y hy j := by
    rw [hv]
    exact flow_zero a h (fun h' => hy (Difference.subset_thicken _ h')) j
  center i j := by rw [hv,flow_center a h]
  flat y hy i j := by
    rw [hc] at hy
    rw [hv]
    exact flow_flat a h hy i j

theorem potential_support (a : Spacing) (h : Layout m H M x) (k : Fin n)
    (y : Site) (hy : y ∉ box M) (i j : Fin 3) : potential a H (x k) i j y = 0 := by
  have he : 2*(H+2) + M/4 ≤ M := by have := h.outer; have := h.wide; omega
  have hh : y-x k ∉ box (2*(H+2)) := by
    intro hz
    exact hy (box_le he (by simpa only [sub_add_cancel] using
      Construction.Displacement.add_mem hz (h.center k)))
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) hh,zero_mul,mul_zero]

theorem flow_pair (a : Spacing) (h : Layout m H M x) :
    pair (thicken (box M)) (force ν U l x) (flow a H x) =
      ∑ k, ∑ i, ∑ j, ∑ y ∈ box M,
        potential a H (x k) i j y * circulation ν U l x i j y := by
  have he : pair (thicken (box M)) (force ν U l x) (flow a H x) =
      ∑ k, pair (thicken (box M)) (force ν U l x) (curl (potential a H (x k))) := by
    unfold pair
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp only [flow,localFlow,curl,Finset.sum_mul]
  rw [he]
  exact Finset.sum_congr rfl fun k _ =>
    pair_curl _ _ (potential_support a h k)

theorem variation_eq (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (h : Layout m H M x)
    (hc : W.χ x = cut m M x) (hv : W.v x = flow a H x) :
    2 * a.val * (velocity ν l x - Tail.gradient ν a U l W x) =
      ∑ k, ∑ i, ∑ j, ∑ y ∈ box M,
        potential a H (x k) i j y * circulation ν U l x i j y := by
  rw [identity hν hU (rigid h hc hv),hv,flow_pair a h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
