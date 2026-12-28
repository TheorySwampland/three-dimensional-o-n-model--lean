module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Twin.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Bound

/-! The mirrored exterior square on a thermal row keeps both
single-sheet denominators. Ordered estimates on the doubled
layers bound the numerator and the partition ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Collision.Replica Collision.Replica.Layer
open Collision.Replica.Free (Dose Legs mirrorLegs)
open Collision.Ring (Gauge leftUnit rightUnitAt exterior exteriorCostAt
  abs_scaled_le_at massAt spinUnit)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn} {n : ℕ}
  {f : K → Dose} {B m : K → ℝ} {Γ : Gauge} {T η Δ δ : ℝ} {i : Fin 3} {k : ℤ} {P N : Legs}

theorem mirror_bound (h : Ordered ν |f| (leftUnit z n) B m T η)
    (hν : Active ν)
    (ha : Across ν i k |f| (leftUnit z n) B) (hf : Signed f)
    (hm : ∀ j, m j ≤ 1/16) (ht : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4)
    (he : Access ν |twin i k f| (leftUnit z n) B (fun _ => leftUnit z n)
      (fun _ => rightUnitAt z Γ n δ) (mirrorLegs i k N ++ P) (mirrorLegs i k P ++ N))
    (s : Finset K) :
    |exterior ν z n i k f s P N| ≤ exteriorCostAt T Γ δ (P.length + N.length) := by
  have ho : Ordered ν |twin i k f| (leftUnit z n) B (twice m) (2*T) η := by
    rw [twin_abs i k hf]
    exact h.twin_ordered_active hν ha hm ht
  have hv := vacuum_pos ν f s
  have hv' := vacuum_pos ν (twin i k f) s
  have h1 : (mirrorLegs i k N ++ P).length = P.length + N.length := by
    simp [mirrorLegs,Nat.add_comm]
  have h2 : (mirrorLegs i k P ++ N).length = P.length + N.length := by simp [mirrorLegs]
  have hr := abs_scaled_le_at (z := z) (n := n) (Γ := Γ) (b := fun _ => δ)
    (ho.read_le_active hν (hf.twin i k) he h1.le h2.le s)
  simp only [massAt, List.map_const', List.prod_replicate, h1,h2, ← two_mul] at hr
  have heq : exterior ν z n i k f s P N =
      (spinUnit z n ^ (2 * (P.length + N.length)) *
        read ν (twin i k f) s (mirrorLegs i k N ++ P) (mirrorLegs i k P ++ N)) *
      (vacuum ν (twin i k f) s / vacuum ν f s ^ 2) := by
    rw [exterior, outerMass, Collision.Replica.Layer.read]
    field_simp
  have hq := (div_le_iff₀ (sq_pos_of_pos hv)).mpr (h.twin_vacuum_active hν ha hf s)
  rw [heq, abs_mul, abs_of_pos (div_pos hv' (sq_pos_of_pos hv))]
  exact mul_le_mul hr hq (by positivity) ((abs_nonneg _).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
