module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-! On a magnetic space with a gap above energy three, every
internally even traceless tensor with the full rotation law has a
strictly improved radial power for its contracted derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial.Mirror (Gain Internal GapAbove)
open Thermal.Infrared.Energy (cut cut_mem cut_norm cut_perp)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q t r δ : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 3)) (hg : Gain (spin G) Δ q) (hq : 2 < q)
    (hδ : 0 < δ) (hgap : GapAbove G Δ δ)

include hδ hgap in
private theorem tail (hu : UnitRadius t) (x : Space G Δ) :
    ‖flow G Δ t (x - cut hc hb 3 x)‖ ≤ t ^ (3+δ) * (2 * ‖x‖) := by
  have hx := Submodule.orthogonal_le (hgap (3+δ) le_rfl) (cut_perp hc hb 3 x)
  refine (Multiple.Expansion.orthogonal_decay hc hb (by positivity) hu hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.1.le _))
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add le_rfl (cut_norm hc hb 3 x))

include hc hb hf hg hq hδ hgap in
theorem decay (v : Family (Space G Δ))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j) = rotate B v i j)
    (hi : ∀ i j, Internal (v i j))
    (ha : Stress.Insertion.Radial.Regular r) (hu : UnitRadius t) (j : Fin 3) :
    ‖∑ i, raised G Δ ha.radius i (flow G Δ t (v i j))‖ ≤
      t ^ (3+δ) * ∑ i, ‖raised G Δ ha.radius i‖ * (2 * ‖v i j‖) := by
  have hz := low_zero hc hb hf hg hq v hs ht hr hi ha hu j
  let F := fun i => raised G Δ ha.radius i (flow G Δ t (v i j - cut hc hb 3 (v i j)))
  have he : ∑ i, F i = ∑ i, raised G Δ ha.radius i (flow G Δ t (v i j)) := by
    simp only [F,map_sub,Finset.sum_sub_distrib,hz,sub_zero]
  rw [← he,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((raised G Δ ha.radius i).le_opNorm _).trans ?_
  rw [mul_left_comm (t^(3+δ))]
  exact mul_le_mul_of_nonneg_left (tail hc hb hδ hgap hu (v i j)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
