module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Mask

/-! The estimates needed for the drift, uniformly under the time and order multipliers.
The grade of a homogeneous insertion determines the multiplier on its input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

namespace Mask

variable (z : Mask K) {F G : Record K → Fin K → Entry V → Unit → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem adds {d : ℕ} {U : (Fin d → V) → ℝ} {k : Fin K} {ξ : Record K}
    (h : Lift.Adds U (G ξ k) (F ξ k)) :
    Lift.Adds U ((z.shift d).act G ξ k) (z.act F ξ k) := by
  refine ⟨fun a ha c => by rw [act,h.1 a ha c,mul_zero],fun r x c => ?_⟩
  rw [act,h.2,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pulse_le (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V)) (ξ : Record K) :
    norm 4 (Lift.pulse site m J Λ I (z.act F ξ)) ≤ norm 4 (Lift.pulse site m J Λ I (F ξ)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _ _) ?_
  rw [unit_sq,unit_sq]
  refine sum_le_sum fun p _ => ?_
  rcases p with ⟨k,a⟩
  change (if k.val < Report.final a then weight site m J Λ I a *
    (z.val k a.1.val * F ξ k (Report.table a) ()) else 0)^2 ≤
    (if k.val < Report.final a then weight site m J Λ I a * F ξ k (Report.table a) () else 0)^2
  split_ifs
  · rw [mul_left_comm,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (z.le _ _))
  · exact le_rfl

end Mask

open Joint (Mark)
variable {s w p δ b C : ℝ} {R : ℕ} {Λ' : Scale ↥(slab s w R)}
  (B : Column S ↥(slab s w R))

theorem masked (hu : 0 < u) (hv : Λ'.v/u ≤ 1/2)
    (h : Joint.Majorants S B.Q B.site m J Λ' p δ b C) (hp : 0 < p) :
    ∃ a : Mark R → Record K → ℝ,
      (∀ U, Joint.One S.chance.tree p δ b (2*C) U (a U)) ∧
      ∀ U : Mark R, ∀ ξ, ∀ z : Mask K, Lift.Cover
        (fun k : Fin K => Lift.cellRows B.site m J (atRadius Λ' hu)
          (U.label s w) k (z.act B.input ξ k)) (a U ξ) := by
  choose D hD hl hz using h
  exact ⟨fun U ξ => 2 * √(norm 4 (D U ξ)),fun U => (hz U).scale hp zero_le_two,
    fun U ξ z => B.mask_cover hu hv _ ξ (hD U ξ) (hl U ξ) z⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
