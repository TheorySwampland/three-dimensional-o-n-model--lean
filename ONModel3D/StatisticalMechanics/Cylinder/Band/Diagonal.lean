module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Reduction
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Spacing
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Integral
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Cost
import Mathlib.Tactic

/-! Arrange the surviving differences in diagonal time and apply the
single common trace estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory
open Periodic (law)
open Cyclic (delta heat)

variable {N L : ℕ+} {β R B : ℝ} {k d a p : ℕ}

theorem diagonal (hβ : 0 ≤ β) (hL : Even L.val) (ha : 0 < a) (hp : 0 < p)
    (hd : 16*a*d ≤ L.val) (hs : 6*p + 10*k ≤ d)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (hu : 2*(k:ℝ)/p ≤ R) (hB : 0 < B)
    (hheat : heat N L β (p*(4*a)) ≤ B * Spectral.partition N L β L.val ^
      ((2 * (p*(4*a):ℕ) : ℝ)/L.val)) (i : Fin N) :
    |∫ σ, Slab.double i k d a σ ∂law N L β L.val| ≤ 4^(4*a*k) * (B * R^(a*k)) := by
  obtain ⟨rev,s,K,hnear,hK,hj,h⟩ := reduction (law N L β L.val) i k d a
  obtain ⟨e,b,q,hq,hlen,hpos⟩ := Slab.spacing ha hd hs hnear hK
  have hh := Cyclic.integral_le hβ hL (by omega : 0 < 4*a) hp rev b
    (fun j => s (e j)) (fun j => K (e j)) q i hlen hpos hq hB hheat
  have he (σ : Cube L → Spin N) :
      (∏ j, delta rev (s (e j)) (K (e j)) i σ) = ∏ j, delta rev (s j) (K j) i σ :=
    e.prod_comp (fun j => delta rev (s j) (K j) i σ)
  simp_rw [he] at hh
  refine h.trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (Cyclic.cost _ hR ?_ ?_) hB.le)) (by positivity))
  · intro j
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hK (e j))) zero_le_two)
      (Nat.cast_nonneg _)).trans hu
  rw [e.sum_comp K]
  exact (Nat.mul_le_mul_right k (by omega)).trans hj

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
