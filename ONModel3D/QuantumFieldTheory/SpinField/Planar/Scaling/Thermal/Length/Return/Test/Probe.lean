module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Probe.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Probe

/-! The ordered charges and probe access use the same active free law
on each mesh. Subtract the bare lattice pair before scaling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter Collision.Replica
open Collision.Ring (Gauge PlanAt Zone Range ScreenAt fields leftUnit rightUnitAt budgetAt cost
  spinUnit spinUnit_pos link probeCost massAt scaled_testCost_at scaled_testUnit)
open Collision.Replica.Free (Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : Path} {z : UnitFn}
    {Γ : Gauge} {C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}
    (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : Return.Odd.CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) (ht : 0 ≤ t)
include hp h hc hR ht

private theorem prepared :
    ∀ᶠ n : ℕ in Γ.net,
      Layer.Ordered (ν n) (fields D z n t) (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (cost M t) T η ∧
      ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
        Range R b → ScreenAt n r D b P N A L Γ →
        Layer.Test (ν n) (fields D z n t) (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
          (fun _ => leftUnit z n) (budgetAt z Γ n b) P N A (leftUnit z n * L) := by
  filter_upwards [Return.Odd.ordered hp h hc, Return.Odd.test hp h hR,(hp.fields_nonneg z ht).filter_mono Γ.late]
    with n ho he hn
  rw [abs_of_nonneg hn] at ho he
  exact ⟨ho.1,he⟩

theorem pair_le :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ → ∀ (s : Finset K) {i j : Site}, i ∈ A → j ∈ A →
      spinUnit z n ^ (P.length + N.length + 4) * Layer.measure (ν n) (fields D z n t) s P N
        (Response.physicalPair (Free.edge (ν n) i j) i j) ≤
          probeCost T P N * massAt Γ b P N * (link (ν n) z n i j + Ring.probeUnit T L ^ 2) *
            Ring.probeUnit T L ^ 2 := by
  filter_upwards [prepared hp h hc hR ht] with n hn b P N A L hb hs s i j hi hj
  have h₁ := hn.1.pair_le_active (h.free n) (hn.2 hb hs) s hi hj
  have h₂ := pow_pos (spinUnit_pos z n) (P.length + N.length + 4)
  refine (mul_le_mul_of_nonneg_left h₁ h₂.le).trans_eq ?_
  rw [pow_add (spinUnit z n) (P.length + N.length),← scaled_testCost_at z Γ T n,
    ← scaled_testUnit z n,show link (ν n) z n i j = spinUnit z n ^ 2 * Free.edge (ν n) i j from rfl]
  ring

theorem triple_le :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ → ∀ (s : Finset K) {i j k : Site} {U : ℝ},
      i ∈ A → j ∈ A → k ∈ A → 0 ≤ U →
      link (ν n) z n i j ≤ U → link (ν n) z n i k ≤ U → link (ν n) z n j k ≤ U →
      spinUnit z n ^ (P.length + N.length + 6) *
        Layer.measure (ν n) (fields D z n t) s P N (Free.triple i j k) ≤
          probeCost T P N * massAt Γ b P N * (U + Ring.probeUnit T L ^ 2) ^ 3 := by
  filter_upwards [prepared hp h hc hR ht] with n hn b P N A L hb hs s i j k U
    hi hj hk hU hij hik hjk
  have hz := sq_pos_of_pos (spinUnit_pos z n)
  have he {x y : Site} (hx : link (ν n) z n x y ≤ U) : Free.edge (ν n) x y ≤ U / spinUnit z n ^ 2 :=
    (le_div_iff₀' hz).mpr hx
  have h₁ := hn.1.triple_le_active (h.free n) (hn.2 hb hs) s hi hj hk (div_nonneg hU hz.le)
    (he hij) (he hik) (he hjk)
  have h₂ := pow_pos (spinUnit_pos z n) (P.length + N.length + 6)
  have hc' : U + Ring.probeUnit T L ^ 2 =
      spinUnit z n ^ 2 * (U / spinUnit z n ^ 2 + Layer.testUnit T (leftUnit z n * L) ^ 2) := by
    rw [mul_add,mul_div_cancel₀ _ hz.ne',← mul_pow,scaled_testUnit]
  refine (mul_le_mul_of_nonneg_left h₁ h₂.le).trans_eq ?_
  rw [pow_add (spinUnit z n) (P.length + N.length),← scaled_testCost_at z Γ T n,hc',
    mul_pow _ _ 3,← pow_mul]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
