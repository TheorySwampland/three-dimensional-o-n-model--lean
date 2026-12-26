module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Energy

/-! The extra noise and the first two corrections in the observation equation cost the
square root of the predictable energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Snapshot Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {k : Fin K} {ξ : Record K} {a : Mark R → ℝ}


namespace Column

variable (B : Column S ↥(slab s w R))

theorem extra_pulse (hs : ∀ k : Fin K, k.val < S.time ξ →
      Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hu : 0 < u) (hv : Λ.v ≤ u) {E : ℝ} (he : 0 ≤ E) (h : B.Budget E)
    (U : Mark R) (ha : 0 ≤ a U) :
    norm 4 (Lift.pulse B.site m J (atRadius Λ hu) (U.label s w) (B.extra ξ)) ≤ 2*E*a U := by
  rw [mul_right_comm]
  refine of_energy he h (by positivity) (fun k hk => ?_) (B.dead_extra ξ)
  exact (cell_enlarge hu hv _ _).trans ((B.extra_le (hs k hk) hk U).trans_eq (by ring))

theorem major_extra (hu : 0 < u) (hv : Λ.v ≤ u) {E : ℝ} (he : 0 ≤ E)
    (h : B.Budget E) (hp : 0 < p) (hM : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (U : Mark R) :
    Joint.One S.chance.tree p δ b (2*E*C) U (fun ξ =>
      norm 4 (Lift.pulse B.site m J (atRadius Λ hu) (U.label s w) (B.extra ξ))) := by
  obtain ⟨a,ha,_,hs⟩ := hM.snapshot B.hQ
  exact ((ha U).scale hp (by positivity : 0 ≤ 2*E)).le hp.le (fun _ => norm_nonneg _ _)
    fun ξ => B.extra_pulse (hs ξ) hu hv he h U ((ha U).nonneg ξ)

end Column

theorem major_correction {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D, 0 < D ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w u δ p b C E : ℝ}
      {Λ : Scale ↥(slab s w R)} (B : Column S ↥(slab s w R)), Λ.A = A →
      Layout Λ J ℓ δ → ∀ hu : 0 < u, u ≤ 1 → Λ.v ≤ u → 0 ≤ C → 0 ≤ E → B.Budget E →
      0 < p → Joint.Majorants S B.Q B.site m J Λ p δ b C → ∀ U : Mark R,
      Joint.One S.chance.tree p δ b
        (D * Lift.price (atRadius Λ hu) * (4^(δ/2) * C * E) * C) U
        (fun ξ => norm 4 (Lift.pulse B.site m J (atRadius Λ hu) (U.label s w)
          (B.correction d ξ))) := by
  obtain ⟨D,hD,h⟩ := correction_le hA d hd
  refine ⟨D,hD,?_⟩
  intro Ω _ μ K J m R ℓ T S s w u δ p b C E Λ B hΛ hr hu hu' hv hC hE he hp hM U
  obtain ⟨a,ha,_,hs⟩ := hM.snapshot B.hQ
  let c := D * Lift.price (atRadius Λ hu) * (4^(δ/2) * C)
  have hc : 0 ≤ c := by have := Lift.price_pos (atRadius Λ hu); unfold c; positivity
  have hd' : 0 ≤ D * Lift.price (atRadius Λ hu) * (4^(δ/2) * C * E) :=
    by rw [← mul_assoc]; exact mul_nonneg hc hE
  refine ((ha U).scale hp hd').le hp.le (fun _ => norm_nonneg _ _) (fun ξ => ?_)
  have h₁ : 0 ≤ c * a U ξ := mul_nonneg hc ((ha U).nonneg ξ)
  refine le_trans (Column.of_energy hE he h₁ (fun k hk => ?_) (B.dead_correction d ξ)) ?_
  · exact (h B hΛ hr (hs ξ k hk) hk hu hu' hv U).trans_eq (by unfold c; ring)
  · exact le_of_eq (by unfold c; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
