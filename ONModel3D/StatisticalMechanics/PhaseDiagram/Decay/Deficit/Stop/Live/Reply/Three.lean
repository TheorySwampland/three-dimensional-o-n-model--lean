module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Weak.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Input

/-! The square function of the third change uses the fourth-order
exposure and the drift on the same three live slots, positive/single.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {z c : ℝ}

theorem third_le (D : Plan T site m τ) (S : Low.Stop T) (I : ↥(slab s w R) → Prop)
    {e} (he : Low.Active site D.step D.start e) (ξ : Record K) :
    norm 2 (Low.keep (fun p _ => I p.2) (Low.rowsThree ((D.family S).F ξ) e)) ≤
      2 * norm 2 (Low.keep (fun p _ => I p.2) (S.fourRows D.Q site D.γ ξ e)) +
      2 * norm 2 (Low.keep (fun p c => I p.2 ∧ Endpoint.count site p.2 (p.1.val+1) < m ∧
        Endpoint.count site c.1 (p.1.val+1) < m ∧ Endpoint.count site c.2 (p.1.val+1) < m)
        (S.thirdRows D.Q D.v ξ)) := by
  let A := Low.keep (fun p _ => I p.2) (S.fourRows D.Q site D.γ ξ e)
  let B := Low.keep (fun p c => I p.2 ∧ Endpoint.count site p.2 (p.1.val+1) < m ∧
    Endpoint.count site c.1 (p.1.val+1) < m ∧ Endpoint.count site c.2 (p.1.val+1) < m)
    (S.thirdRows D.Q D.v ξ)
  let F := (D.family S).F ξ
  have h : norm 2 (Low.keep (fun p _ => I p.2) (Low.rowsThree F e)) ≤
      norm 2 ((2:ℝ) • (A+B)) := by
    refine Low.norm_two_le fun p c => ?_
    have hf : F.τ = S.time ξ := rfl
    by_cases h₁ : I p.2
    swap
    · simp [Low.keep,h₁]
    by_cases h₂ : p.1.val < S.time ξ
    swap
    · simp [Low.keep,Low.rowsThree,Low.coefThree,Low.Flow.on,hf,h₂]
    by_cases h₃ : p.1.val < min (e p.2) (min (e c.1) (e c.2))
    swap
    · by_cases hx : p.1.val < e p.2
      · by_cases hy : p.1.val < e c.1
        · have hz : ¬ p.1.val < e c.2 := fun h => h₃ (lt_min hx (lt_min hy h))
          simp [Low.keep,Low.rowsThree,Low.coefThree,Low.Flow.on,hz]
        · simp [Low.keep,Low.rowsThree,Low.coefThree,Low.Flow.on,hy]
      · simp [Low.keep,Low.rowsThree,Low.coefThree,Low.Flow.on,hx]
    obtain ⟨hx,hc⟩ := lt_min_iff.mp h₃
    obtain ⟨hy,hz⟩ := lt_min_iff.mp hc
    have h₄ : F.third p.1 p.2 c.1 c.2 =
        Low.upTo (S.time ξ) p.1 (D.γ p.1 ξ) *
          Low.cumulantAt T D.Q p.1.val ξ (Fin.cons (site p.1) ![p.2,c.1,c.2]) +
        S.thirdRows D.Q D.v ξ p c :=
      Low.upTo_split (n := 3) D.tame (fun k => D.shift k ξ) (S.good ξ)
        (fun k => D.signal k ξ) p.1 ![p.2,c.1,c.2]
    have hθ : |F.θ p.1| ≤ 2 := ((D.family S).law.observed ξ).strength _
    simp only [Low.keep,Low.rowsThree,Low.coefThree,Low.Flow.on,Matrix.of_apply,hf,h₂,hx,hy,hz,
      and_self,ite_true,one_mul,h₄,A,B,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
      Low.Stop.fourRows,h₃,h₁,he.held _ _ hx,he.held _ _ hy,he.held _ _ hz]
    rw [abs_mul,abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
  rw [Schatten.norm_smul (by norm_num),abs_two] at h
  rw [← mul_add]
  exact h.trans (mul_le_mul_of_nonneg_left (Schatten.norm_add_le (by norm_num) A B) zero_le_two)

theorem four (hr : Replies S D.Q site m D.γ D.v p δ B z σ) (hp : 1 ≤ p) (hB : 1 ≤ B)
    (h : 2*z + 2*σ ≤ b) (I : Mark R) {e} (he : Low.Active site D.step D.start e) :
    One S.chance.tree p δ B b I (fun ξ =>
      norm 2 (Low.keep (fun p _ => Lift.test (I.label s w) p.2)
        (Low.rowsThree ((D.family S).F ξ) e))) := by
  have hp' := zero_lt_one.trans_le hp
  have h₁ := (hr.four I e he.held).scale hp' zero_le_two
  have h₂ := (hr.third I).scale hp' zero_le_two
  exact (((h₁.add hp h₂).mono (zero_le_one.trans hB) h).le hp'.le
    (fun _ => Schatten.norm_nonneg 2 _) (D.third_le S _ he))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
