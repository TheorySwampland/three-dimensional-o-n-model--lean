module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Pure

/-! Total variation of the pure correction, paid by the energy of the added signal.
Each individual report is included, up to and including the last observation. -/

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

theorem energy_le {E : ℝ} (hE : 0 ≤ E) (h : B.Budget E) (hl : k.val < S.time ξ) :
    B.energy ξ k ≤ E := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hE ?_
  rw [energy_sq]
  exact (single_le_sum (s := univ.filter fun i : Fin K => i.val < S.time ξ)
    (f := fun i => T.mean i.val ξ fun ω => B.v i ξ ω ^ 2)
    (fun _ _ => T.mean_nonneg fun _ => sq_nonneg _)
    (mem_filter.mpr ⟨mem_univ k,hl⟩)).trans (h ξ)

theorem pure_total {D A E : ℝ} (hrule : Rule A D) (hΛ : Λ.A = A) (hr : Layout Λ J ℓ δ)
    (hs : ∀ k : Fin K, k.val < S.time ξ → Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hC : 1 ≤ C) (hu : 0 < u) (hu' : u ≤ 1) (hv : Λ.v ≤ u)
    (hE : 0 ≤ E) (h : B.Budget E)
    (hm : multiplier D (atRadius Λ hu) δ C * E ≤ 1/10000)
    (U : Mark R) (ha : 0 ≤ a U) :
    (∑ k : Fin K with k.val < S.time ξ, norm 4 (Lift.cellRows B.site m J (atRadius Λ hu)
      (U.label s w) k (B.pure ξ k))) ≤
      10000 * (multiplier D (atRadius Λ hu) δ C * E)^2 * a U := by
  let t := multiplier D (atRadius Λ hu) δ C
  have ht : 0 ≤ t := zero_le_two.trans (hrule.two_le hr hu hu' hC)
  have h₁ : (∑ k : Fin K with k.val < S.time ξ, (t * B.energy ξ k)^2) ≤ (t*E)^2 := by
    simp only [mul_pow,energy_sq,← mul_sum]
    exact mul_le_mul_of_nonneg_left (h ξ) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 10000)) ha)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hl := (mem_filter.mp hk).2
  exact B.pure_le hrule hΛ hr (hs k hl) hl hC hu hu' hv
    ((mul_le_mul_of_nonneg_left (B.energy_le hE h hl) ht).trans hm) U

end Column

/-- The marked cost is small in both the deterministic and the external norms. -/
def Charged (B : Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b C : ℝ) (F : Stream K ↥(slab s w R)) : Prop :=
  ∀ U : Mark R, ∃ a : Record K → ℝ, Joint.One S.chance.tree p δ b C U a ∧
    Charge B.site m J Λ (U.label s w) S.time F a

theorem pure_charged {D A E : ℝ} (B : Column S ↥(slab s w R))
    (hrule : Rule A D) (hΛ : Λ.A = A) (hr : Layout Λ J ℓ δ)
    (hM : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (hp : 0 < p) (hC : 1 ≤ C) (hu : 0 < u) (hu' : u ≤ 1) (hv : Λ.v ≤ u)
    (hE : 0 ≤ E) (h : B.Budget E)
    (hm : multiplier D (atRadius Λ hu) δ C * E ≤ 1/10000) :
    Charged B m J (atRadius Λ hu) p δ b
      (10000 * (multiplier D (atRadius Λ hu) δ C * E)^2 * C) B.pure := by
  obtain ⟨a,ha,_,hs⟩ := hM.snapshot B.hQ
  intro U
  exact ⟨_,(ha U).scale hp (by positivity : 0 ≤ 10000 * (multiplier D (atRadius Λ hu) δ C * E)^2),
    Charge.of_total fun ξ => B.pure_total hrule hΛ hr (hs ξ) hC hu hu' hv hE h hm U
      ((ha U).nonneg ξ)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
