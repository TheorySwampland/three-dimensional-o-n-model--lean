module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Factor

/-! The price of all last steps of a fixed terminal group, with both marks and all
strong/weak choices. See onset/jump.md (1), (3)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

theorem Jump.cost_two {Ω : Type} [Fintype Ω] {U : Schatten.Tree Ω}
    {r R : ℕ} {D P ρ p δ B C : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hC : 0 ≤ C) (I I' : Mark R)
    {X Y : Ω → ℝ} (hX : One U p δ B C I X) (hY : One U p δ B C I' Y) :
    Two U p δ B (32 * (4*(4+D)) * (r:ℝ)^3 * P * ρ * (1+C)^4) I I'
      (fun ξ => 32 * cost D r P ρ C (I.size^δ) (X ξ) (Y ξ)) := by
  have hp' : 0 < p := by linarith
  have hi := I.size_pos
  have h₁ : One U p δ B (1+C) I (fun _ => (1+C)*I.size^δ) :=
    One.of_const hp' hB (by positivity) hδ (fun _ => by positivity) fun _ => le_rfl
  have h₂ := (h₁.add hp hX).mul hp' (by positivity) hC hY
  have h₃ := h₂.scale hp' (show 0 ≤ 32 * (4*(4+D)) * (r:ℝ)^3 * P * ρ by positivity)
  refine Two.le (h₃.mono (by linarith) ?_) hp'.le (fun ξ => ?_) (fun ξ => le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [pow_nonneg hC 3,pow_nonneg hC 4]
  · exact mul_nonneg (by norm_num) (cost_nonneg hD hP hρ hC (by positivity)
      (hX.nonneg ξ) (hY.nonneg ξ))
  · unfold cost; ring

/-- One price, paid once for each group, controlling every live test in that group. -/
theorem jump_price {A : ℝ} (hA : 1 ≤ A) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K R : ℕ} {T : Walk μ K}
      {s w : ℝ} {S : Low.Stop T} {Q : ↥(slab s w R) → Ω → ℝ}
      {site : Fin K → ↥(slab s w R)} {m J ℓ : ℕ} {Λ : Scale ↥(slab s w R)} {p δ B C : ℝ},
      Λ.A = A → Layout Λ J ℓ δ → 1 ≤ p → 1 ≤ B → 0 ≤ C → (∀ x, Walk.Tame μ (Q x)) →
      Majorants S Q site m J Λ p δ B C →
      ∀ (I I' : Mark R) (χ : Cell J K ↥(slab s w R) → ℝ) (r : ℕ) (ρ : ℝ), 0 ≤ ρ →
      ∃ f : Record K → ℝ, Two S.chance.tree p δ B
        (D * (r:ℝ)^3 * Lift.price Λ * ρ * (1+C)^4) I I' f ∧
        ∀ j : Fin K, ∀ ξ, j.val < S.time ξ →
          Suborder site m Λ.v j (I.label s w) χ r (T.pairTable Q j.val ξ) ρ (I.size^δ) →
          Row.Jump (raise Report.final χ (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v
            (I'.label s w)) Report.table j (T.heat Q j ξ)) (f ξ^2) := by
  obtain ⟨D₁,h₁,c₁⟩ := column_add hA 1 (by decide)
  obtain ⟨D₂,h₂,c₂⟩ := column_add hA 2 (by decide)
  obtain ⟨D₃,h₃,c₃⟩ := column_add hA 3 (by decide)
  let D := D₁+D₂+D₃
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨32 * (4*(4+D)),by positivity,fun {Ω} _ {μ K R T s w S Q site m J ℓ Λ p δ B C}
    hΛ hr hp hB hC hQ h I I' χ r ρ hρ => ?_⟩
  obtain ⟨a,ha,_,hs⟩ := h.snapshot hQ
  have hP := Lift.price_pos Λ
  refine ⟨_,Jump.cost_two hD hP.le hρ hp hr.positive.le hB hC I I' (ha I) (ha I'),
    fun j ξ hj hχ => ?_⟩
  have h' := hs ξ j hj
  obtain ⟨Z,hZ,hz⟩ := h'.realize_pair
  have hy := (ha I').nonneg ξ
  intro L _ X
  refine h'.single_step hr hχ hρ hD (S.small ξ j hj) hZ I' (fun d _ hd Z' hZ' => ?_) X
  have hd' := NeZero.pos d
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · refine (c₁ hΛ hr h' hZ hz I' hZ').trans ?_
    gcongr
    unfold D; linarith
  · refine (c₂ hΛ hr h' hZ hz I' hZ').trans ?_
    gcongr
    unfold D; linarith
  · refine (c₃ hΛ hr h' hZ hz I' hZ').trans ?_
    gcongr
    unfold D; linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
