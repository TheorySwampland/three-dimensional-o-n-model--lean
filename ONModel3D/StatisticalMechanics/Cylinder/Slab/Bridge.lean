module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Disintegrate
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Square
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Contract
import Mathlib.Tactic

/-! Marginalizing the unused layers gives the same quadratic form
as the positive transfer acting on the two endpoint coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Increment (density path bridge)

def twice (n : ℕ) (F : Path N L m → ℝ) (s : Path N L (extent m n)) :=
  F (first m n s) * F (second m n s)

theorem continuous_twice (n : ℕ) {F : Path N L m → ℝ} (hF : Continuous F) :
    Continuous (twice n F) := by
  have hf : Continuous (first (N := N) (L := L) m n) :=
    continuous_pi fun _ => continuous_apply _
  have hs : Continuous (second (N := N) (L := L) m n) :=
    continuous_pi fun _ => continuous_apply _
  exact (hF.comp hf).mul (hF.comp hs)

def bridgeTerm (β : ℝ) (n : ℕ) (F : Path N L m → ℝ) (s : Path N L (extent m n)) :=
  twice n F s * P N L β (n+1) (s (Fin.last (extent m n))) (s 0) * density β (extent m n) s

theorem continuous_bridgeTerm (β : ℝ) (n : ℕ) {F : Path N L m → ℝ} (hF : Continuous F) :
    Continuous (bridgeTerm β n F) := by
  have hc := (continuous_twice n hF).mul (Increment.continuous_back N L β (extent m n) (n+1))
  exact hc.mul (Increment.continuous_density N L β (extent m n))

theorem bridge_splice (β : ℝ) (n : ℕ) (F : Path N L m → ℝ) (s t : Path N L m)
    (z : Fin n → Layer N L) :
    bridgeTerm β n F (splice s t z) =
      (F s * density β m s * P N L β (n+1) (s 0) (t 0) * (F t * density β m t)) *
      corridor β (s (Fin.last m)) (t (Fin.last m)) z := by
  rw [bridgeTerm, twice, first_splice, second_splice, splice_zero, splice_last, splice_density,
    P_symm β (n+1) (s 0)]
  ring

theorem bridge_pair (β : ℝ) (n : ℕ) {F : Path N L m → ℝ} (hF : Continuous F) :
    bridge β (extent m n) (n+1) (twice n F) =
      pair β (n+1) (fun s => F s * density β m s) := by
  refine (integral_splice β (m := m) (n := n) (continuous_bridgeTerm β n hF)).trans ?_
  unfold pair
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [bridge_splice, integral_const_mul, integral_corridor, join]
  ring

theorem path_bridge (hβ : 0 ≤ β) (hm : 0 < m) (n : ℕ) {F : Path N L m → ℝ}
    (hF : Continuous F) :
    path β m F ^ 2 ≤ bridge β (extent m n) (n+1) (twice n F) :=
  (path_square hβ hm (Nat.succ_pos n) hF).trans_eq (bridge_pair β n hF).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
