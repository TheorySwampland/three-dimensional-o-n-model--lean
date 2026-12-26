module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Probe.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Access

/-! Uniform probe estimates on the mesh filter of a fixed gauge.
In the two-probe word the bare lattice correlation is subtracted before
scaling. The remaining upper bound uses a single scaled link. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter Replica
open Free (Legs)

namespace PlanAt

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Γ : Gauge} {C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}
    (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) (ht : 0 ≤ t)
include hp h hc hR ht

private theorem prepared :
    ∀ᶠ n : ℕ in Γ.net,
      Layer.Ordered ν (fields D z n t) (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (cost M t) T η ∧
      ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
        Range R b → ScreenAt n r D b P N A L Γ →
        Layer.Test ν (fields D z n t) (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
          (fun _ => leftUnit z n) (budgetAt z Γ n b) P N A (leftUnit z n * L) := by
  filter_upwards [hp.ordered h hc,hp.test h hR,(hp.fields_nonneg z ht).filter_mono Γ.late]
    with n ho he hn
  rw [abs_of_nonneg hn] at ho he
  exact ⟨ho.1,he⟩

theorem single_le :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ → ∀ (s : Finset K) {i : Site}, i ∈ A →
      |spinUnit z n ^ (P.length + N.length + 2) *
        Layer.measure ν (fields D z n t) s P N (Probe.single i)| ≤
          probeCost T P N * massAt Γ b P N * probeUnit T L ^ 2 := by
  filter_upwards [hp.prepared h hc hR ht] with n hn b P N A L hb hs s i hi
  have h₁ := hn.1.single_le h.free (hn.2 hb hs) s hi
  have h₂ := pow_pos (spinUnit_pos z n) (P.length + N.length + 2)
  rw [abs_mul,abs_of_pos h₂]
  refine (mul_le_mul_of_nonneg_left h₁ h₂.le).trans_eq ?_
  rw [pow_add,← scaled_testCost_at z Γ T n,← scaled_testUnit z n,mul_pow]
  exact mul_mul_mul_comm _ _ _ _

theorem pair_le :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ → ∀ (s : Finset K) {i j : Site}, i ∈ A → j ∈ A →
      spinUnit z n ^ (P.length + N.length + 4) * Layer.measure ν (fields D z n t) s P N
        (Response.physicalPair (Free.edge ν i j) i j) ≤
          probeCost T P N * massAt Γ b P N * (link ν z n i j + probeUnit T L ^ 2) *
            probeUnit T L ^ 2 := by
  filter_upwards [hp.prepared h hc hR ht] with n hn b P N A L hb hs s i j hi hj
  have h₁ := hn.1.pair_le h.free (hn.2 hb hs) s hi hj
  have h₂ := pow_pos (spinUnit_pos z n) (P.length + N.length + 4)
  refine (mul_le_mul_of_nonneg_left h₁ h₂.le).trans_eq ?_
  rw [pow_add (spinUnit z n) (P.length + N.length),← scaled_testCost_at z Γ T n,
    ← scaled_testUnit z n,show link ν z n i j = spinUnit z n ^ 2 * Free.edge ν i j from rfl]
  ring

theorem triple_le :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ → ∀ (s : Finset K) {i j k : Site} {U : ℝ},
      i ∈ A → j ∈ A → k ∈ A → 0 ≤ U →
      link ν z n i j ≤ U → link ν z n i k ≤ U → link ν z n j k ≤ U →
      spinUnit z n ^ (P.length + N.length + 6) *
        Layer.measure ν (fields D z n t) s P N (Free.triple i j k) ≤
          probeCost T P N * massAt Γ b P N * (U + probeUnit T L ^ 2) ^ 3 := by
  filter_upwards [hp.prepared h hc hR ht] with n hn b P N A L hb hs s i j k U
    hi hj hk hU hij hik hjk
  have hz := sq_pos_of_pos (spinUnit_pos z n)
  have he {x y : Site} (hx : link ν z n x y ≤ U) : Free.edge ν x y ≤ U / spinUnit z n ^ 2 :=
    (le_div_iff₀' hz).mpr hx
  have h₁ := hn.1.triple_le h.free (hn.2 hb hs) s hi hj hk (div_nonneg hU hz.le)
    (he hij) (he hik) (he hjk)
  have h₂ := pow_pos (spinUnit_pos z n) (P.length + N.length + 6)
  have hc' : U + probeUnit T L ^ 2 =
      spinUnit z n ^ 2 * (U / spinUnit z n ^ 2 + Layer.testUnit T (leftUnit z n * L) ^ 2) := by
    rw [mul_add,mul_div_cancel₀ _ hz.ne',← mul_pow,scaled_testUnit]
  refine (mul_le_mul_of_nonneg_left h₁ h₂.le).trans_eq ?_
  rw [pow_add (spinUnit z n) (P.length + N.length),← scaled_testCost_at z Γ T n,hc',
    mul_pow _ _ 3,← pow_mul]
  exact mul_mul_mul_comm _ _ _ _

end PlanAt

namespace Plan

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}
    (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ u ∈ R, 0 < u) (ht : 0 ≤ t)
include hp h hg hc hR ht

theorem single_le :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → Screen n r D b P N A L Δ → ∀ (s : Finset K) {i : Site}, i ∈ A →
      |spinUnit z n ^ (P.length + N.length + 2) *
        Layer.measure ν (fields D z n t) s P N (Probe.single i)| ≤
          probeCost T P N * mass Δ b P N * probeUnit T L ^ 2 := by
  filter_upwards [hp.general.single_le (h.control hg) hc.general hR ht] with n hn b P N A L hb hs
  exact hn hb hs.general

theorem pair_le :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → Screen n r D b P N A L Δ → ∀ (s : Finset K) {i j : Site}, i ∈ A → j ∈ A →
      spinUnit z n ^ (P.length + N.length + 4) * Layer.measure ν (fields D z n t) s P N
        (Response.physicalPair (Free.edge ν i j) i j) ≤
          probeCost T P N * mass Δ b P N * (link ν z n i j + probeUnit T L ^ 2) *
            probeUnit T L ^ 2 := by
  filter_upwards [hp.general.pair_le (h.control hg) hc.general hR ht] with n hn b P N A L hb hs
  exact hn hb hs.general

theorem triple_le :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → Screen n r D b P N A L Δ → ∀ (s : Finset K) {i j k : Site} {U : ℝ},
      i ∈ A → j ∈ A → k ∈ A → 0 ≤ U →
      link ν z n i j ≤ U → link ν z n i k ≤ U → link ν z n j k ≤ U →
      spinUnit z n ^ (P.length + N.length + 6) *
        Layer.measure ν (fields D z n t) s P N (Free.triple i j k) ≤
          probeCost T P N * mass Δ b P N * (U + probeUnit T L ^ 2) ^ 3 := by
  filter_upwards [hp.general.triple_le (h.control hg) hc.general hR ht] with n hn b P N A L hb hs
  exact hn hb hs.general

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
