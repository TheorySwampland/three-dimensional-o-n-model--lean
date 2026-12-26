module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Fixed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion.Word

/-! A linear probe can be applied before the finite sum over replica
assignments. The magnetic normalization and the separate vacuum
factors are independent of the assignment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading)
open Collision.Ring (Stack spinUnit)
open Replica

variable (L : Reading →ₗ[ℝ] ℝ) (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (p q : List Site)

theorem map_fixed :
    L (fixed ν z S n p q) = Odd.avg p q (fun U V => L (extra ν z S n U V)) := by
  unfold fixed
  simp only [Odd.avg, div_eq_inv_mul, map_scale, map_finset]

theorem fixed_block {F : Sample Site → ℝ} (hc : Continuous F)
    (he : ∀ U V, L (extra ν z S n U V) = spinUnit z n ^ (U.length + V.length) *
      Layer.measure ν (S.field z n) Finset.univ U V F) :
    L (fixed ν z S n p q) = spinUnit z n ^ (p.length + q.length) /
      Layer.vacuum ν (S.field z n) Finset.univ / 2 ^ (p.length + q.length) *
        Free.block ν (Layer.total (S.field z n) Finset.univ) p q F := by
  rw [map_fixed, Free.block_eq _ _ _ _ hc]
  simp only [Odd.avg, he, Replica.Probe.assign_length, Layer.measure,
    ← Finset.mul_sum, ← Finset.sum_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
