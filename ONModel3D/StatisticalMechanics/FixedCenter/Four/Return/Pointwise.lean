module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Return.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge each marked edge at most twice. Raising all affected
squared radii to one dominates the actual replacement at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return

open MeasureTheory Four.Stream
open Five.Exchange (Cost)
open Five.Transfer (extra)
open Five.Closure (p q)

variable {N : ℕ+} {V E : Type} {m : ℕ} {D t : ℝ}

theorem extra_nonneg (A : Cost N D) (hD : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1) :
    0 ≤ extra A t :=
  add_nonneg (A.loss_nonneg hD ht ht') (mul_nonneg (zero_lt_one.trans Five.Closure.q_gt).le
    A.one_nonneg)

variable [DecidableEq V] [DecidableEq E] (G : Graph N V E)

theorem table_le (z : Reload.Sample N V E m) :
    table G (Reload.out G z).1.1 ≤
      Five.Amplify.raised (Fill.X G z.2.1) 1 (table G z.1.1.1) := by
  intro i
  by_cases hi : i ∈ Fill.X G z.2.1
  · rw [Five.Amplify.raised_of_mem hi]
    exact (mem_table G _).2 i
  rw [Five.Amplify.raised_of_notMem hi]
  change Moderate.planar G.c G.d ((Fill.X G z.2.1).piecewise z.2.2.1.1 z.1.1.1 i) ≤
    Moderate.planar G.c G.d (z.1.1.1 i)
  rw [Finset.piecewise_eq_of_notMem _ _ _ hi]

variable [Fintype V] [Fintype E] {G}

theorem pointwise (v : E → ℝ) (A : Cost N D)
    (net : Five.Network G.u G.v (fun _ => G.β) D) (l : ℕ)
    (ht : 0 < t) (ht' : t ≤ 1) (z : Reload.Sample N V E m) :
    p * Real.log (Tilted.original G (fun e => 2^l * v e)
      (Rotation.world G (Real.pi/2) (Reload.out G z)).1.1) ≤
      price G v A l t z.1.1.1 + extra A t * 2 * Reload.count z := by
  let B := Fill.X G z.2.1
  have hc : (B.card:ℝ) ≤ 2 * Reload.count z := by
    unfold B Reload.count
    exact_mod_cast Fill.card_X G z.2.1
  have hb : Five.Split.Box (1 : V → ℝ) := ⟨fun _ => zero_lt_one, le_rfl⟩
  have hr := Five.Transfer.replace net hb A v l t B (mem_table G z.1.1.1)
  have he := Moderate.Exchange.tableGain_mono (u := G.u) (v := G.v) net.strength (fun e => 2^l * v e) (table_le G z)
  rw [rotated, mul_assoc (extra A t)]
  exact (mul_le_mul_of_nonneg_left he (zero_lt_one.trans Five.Closure.p_gt).le).trans
    (hr.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hc (extra_nonneg A net.nonneg ht ht')) _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return
end
