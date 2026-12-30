module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Replacement
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum a finite list of possible simultaneous hits.
A single volume factor is charged before the sum over all sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset
open scoped Classical

variable {T : Type} {P : Finset (Finset T)} {m : ℕ} {H D q B ε : ℝ}

structure Count (P : Finset (Finset T)) (m : ℕ) (H D : ℝ) : Prop where
  size : ∀ S ∈ P, m ≤ S.card
  many : ∀ k ≥ m, ((P.filter fun S => S.card = k).card : ℝ) ≤ H*D^k

theorem Count.fiber (h : Count P m H D) (hq : 0 ≤ q) {k : ℕ} (hk : m ≤ k) :
    (∑ S ∈ P.filter (fun S => S.card = k), q^S.card) ≤ H*(D*q)^k := by
  calc
    _ = ∑ _S ∈ P.filter (fun S => S.card = k), q^k :=
      sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.many k hk) (pow_nonneg hq _)

variable [Fintype T]

theorem Count.bound (h : Count P m H D) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hq : 0 ≤ q) (hl : D*q ≤ 1/2) :
    total P q ≤ 2*H*(D*q)^m := by
  let I := Ico m (Fintype.card T + 1)
  have hm : ∀ S ∈ P, S.card ∈ I := fun S hs =>
    mem_Ico.mpr ⟨h.size S hs,Nat.lt_succ_of_le (card_le_univ _)⟩
  have hq' : D*q < 1 := by linarith
  have h₀ := mul_nonneg hD hq
  unfold total
  rw [← sum_fiberwise_of_maps_to (g := fun S => S.card) hm]
  calc
    _ ≤ ∑ k ∈ I, H*(D*q)^k := sum_le_sum fun _ hk => h.fiber hq (mem_Ico.mp hk).1
    _ ≤ H*((D*q)^m/(1-D*q)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one h₀ hq') hH
    _ ≤ H*(2*(D*q)^m) := by
      apply mul_le_mul_of_nonneg_left _ hH
      rw [div_le_iff₀ (sub_pos.mpr hq')]
      linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg h₀ m)]
    _ = _ := by ring

theorem Count.budget (h : Count P m H D) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hq : 0 < q) (hu : q ≤ 1) (hB : 0 ≤ B) (hl : D*q ≤ 1/2)
    (hc : 2*H*(D*q)^m ≤ min ε (q^2)) (hp : 3*B*q ≤ 1) :
    Budget P ε q B := by
  obtain ⟨he,h₂⟩ := le_min_iff.mp ((h.bound hH hD hq.le hl).trans hc)
  refine ⟨hq,hu,hB,he,?_⟩
  calc
    _ ≤ B*(q^2+q^2+q^2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) hB
    _ = 3*B*q*q := by ring
    _ ≤ _ := mul_le_of_le_one_left hq.le hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
