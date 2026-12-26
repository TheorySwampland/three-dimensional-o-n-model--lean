module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Comparison
import Mathlib.Tactic

/-! A periodic expectation of diagonal finite differences controlled by one skew heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β : ℝ}

theorem integral_le (hβ : 0 ≤ β) (hL : Even L.val) {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (rev : Bool) (b : ZMod L.val) (s : Fin m → Diagonal.Site L)
    (k q : Fin m → ℕ) (i : Fin N)
    (hlen : ∑ j, Diagonal.span p (k j) (q j) = L.val)
    (hpos : ∀ j, Diagonal.level rev (s j) = b + ↑(∑ l ∈ Finset.Iio j, Diagonal.span p (k l) (q l)) + ↑(2*p))
    (hq : ∀ j, 2*p ≤ q j) {B : ℝ} (_hB : 0 < B)
    (hheat : heat N L β (p*m) ≤ B * Spectral.partition N L β L.val ^ ((2 * (p*m:ℕ) : ℝ)/L.val)) :
    |∫ σ, ∏ j, delta rev (s j) (k j) i σ ∂Periodic.law N L β L.val| ≤ B * ∏ j, (2*(k j:ℝ)/p)^(k j) :=
  integral_grid hβ hL hm hp rev b s k q i hlen hpos hq hheat
    fun n => Diagonal.heat_le L β (point N n) (weight N n) hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
