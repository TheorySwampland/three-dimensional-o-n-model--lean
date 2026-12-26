module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Limit
import Mathlib.Tactic

/-! Passing the unnormalized bounds to the continuum before using a skew heat estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β : ℝ}

theorem integral_grid (hβ : 0 ≤ β) (hL : Even L.val) {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (rev : Bool) (b : ZMod L.val) (s : Fin m → Diagonal.Site L)
    (k q : Fin m → ℕ) (i : Fin N)
    (hlen : ∑ j, Diagonal.span p (k j) (q j) = L.val)
    (hpos : ∀ j, Diagonal.level rev (s j) = b + ↑(∑ l ∈ Finset.Iio j, Diagonal.span p (k l) (q l)) + ↑(2*p))
    (hq : ∀ j, 2*p ≤ q j) {B : ℝ}
    (hheat : heat N L β (p*m) ≤ B * Spectral.partition N L β L.val ^ ((2 * (p*m:ℕ) : ℝ)/L.val))
    (hgrid : ∀ n, (Diagonal.D L β (point N n) (weight N n) ^ L.val).trace ≤
      (Diagonal.total (L := L) β (point N n) (weight N n) (fun _ => 1)) ^ 2) :
    |∫ σ, ∏ j, delta rev (s j) (k j) i σ ∂Periodic.law N L β L.val| ≤ B * ∏ j, (2*(k j:ℝ)/p)^(k j) := by
  have hL' : 2 ≤ L.val := by
    obtain ⟨j, hj⟩ := hL
    have := L.pos
    omega
  have hd : 2*(p*m) ≤ L.val := by
    have := step_count k q hq hlen
    rw [← Nat.mul_assoc]
    omega
  have hpos' := Periodic.partition_pos N L hβ hL'
  have : NeZero (2*(p*m)) := ⟨by positivity⟩
  refine cancel_partition L.pos hd hpos' (prod_nonneg fun _ _ => by positivity) hheat ?_
  have ha := (test_limit N L hβ hL' _ (continuous_product rev s k i)).abs
  have hz := (total_limit N L hβ hL').abs.rpow_const
    (p := (((L.val - 2*(p*m) : ℕ) : ℝ) / L.val)) (.inr (by positivity))
  have hh := heat_limit N L β (p*m)
  exact le_of_tendsto_of_tendsto' ha ((hh.mul hz).mul tendsto_const_nhds)
    fun n => atomic_power β (point N n) (weight N n) hm hp rev b s k q i hlen hpos hq (hgrid n)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
