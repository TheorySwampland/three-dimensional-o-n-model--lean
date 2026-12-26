module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.CriticalCut
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Box
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! Both costs of a stopped bridge can be bounded in every free volume
containing the box and the sink. Only the response up to the last jump
uses the cutoff. The double mark uses the two original endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Cut

open NonGaussian Bridge Scaling.Endpoint
open NonGaussian.Threshold (betaChi_pos twoPoint_nonneg)
open StatisticalMechanics.Directional (adjacent)

variable {ν : State} {R : ℕ} {t s η : Site → ℝ} {Λ : Finset Site}

local notation "G" => freeGraph betaChi_pos.le Λ

private theorem pair_le (hν : IsFreeBoundaryState betaChi ν) (a b x : ↥Λ) :
    pairResponse G 1 a b x ≤ fourPoint ν a.val b.val x.val x.val := by
  simp only [pairResponse_eq, Graph.weaken_one, Pi.one_apply, Real.sqrt_one, one_mul]
  refine (Occupation.full hν _).trans_eq ?_
  rw [map_div, map_mul, map_pow, Arm.relabel_evaluation, Arm.relabel_evaluation,
    Arm.relabel_evaluation, sq]
  rfl

theorem mark_le (hν : IsFreeBoundaryState betaChi ν) (h : box R ⊆ Λ)
    (ho : (0 : Site) ∈ Λ) (hb : sink R ∈ Λ) (hη : 0 ≤ η) (hz : ∀ x ∉ box R, η x = 0) :
    (∑ x, η x.val * pairResponse G 1 ⟨0, ho⟩ ⟨sink R, hb⟩ x) ≤
      ∑ y ∈ box R, η y * visit ν R y := by
  rw [← Chain.Lattice.sum_inside h (F := fun y => η y * visit ν R y)
    (fun y hy => by rw [hz _ hy, zero_mul])]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (pair_le hν _ _ x) (hη x.val)

theorem jump_le (hν : IsFreeBoundaryState betaChi ν) (h : box R ⊆ Λ)
    (ho : (0 : Site) ∈ Λ) (hb : sink R ∈ Λ) (hs : 0 ≤ s) (hz : ∀ x ∉ box R, t x = 0) :
    (∑ u, ∑ v, (G).jump u v * response G (fun i => t i.val) ⟨0, ho⟩ u *
      s v.val * response G 1 v ⟨sink R, hb⟩) ≤
      3 * betaChi * ∑ x ∈ box R, ∑ y ∈ adjacent x,
        inside R t x * s y * twoPoint ν (sink R - y) := by
  let F (x y : Site) := inside R t x * s y * twoPoint ν (sink R - y)
  have hF (x y) : 0 ≤ F x y :=
    mul_nonneg (mul_nonneg (inside_nonneg _ _ _) (hs y)) (twoPoint_nonneg hν _)
  have hzero (x) (hx : x ∉ box R) (y) : F x y = 0 := by simp [F, inside, hx]
  refine le_trans ?_ (jump_bound h F hF hzero)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  rw [response_inside h hz ho u]
  have hn := mul_nonneg (mul_nonneg ((G).jump_nonneg u v) (inside_nonneg R t u.val)) (hs v.val)
  exact (mul_le_mul_of_nonneg_left (response_le_twoPoint hν le_rfl v ⟨sink R, hb⟩) hn).trans_eq
    (by simp only [F, mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Cut
