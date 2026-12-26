module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Weak.Stopped

/-! Uniform moment constants. The fourth-sum estimate uses the fixed
upper bound four on the squared gains times the number of phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {c C : ℝ}

theorem family_four (D : Plan T site m τ) (S : Low.Stop T) :
    let G := D.family S
    Low.Family S.chance.tree G.ε G.F G.c G.step G.start G.γ G.δ₁ G.δ₂ 4 G.N := by
  let G := D.family S
  have h := G.law
  refine ⟨fun ξ => ?_,h.symmetric,h.drift,h.strength,h.known⟩
  have hξ := h.observed ξ
  exact ⟨hξ.sweep,hξ.short,by norm_num,fun k => (hξ.gain k).trans
    (div_le_div_of_nonneg_right G.small (Nat.cast_nonneg _)),hξ.strength,hξ.first,hξ.second⟩

/-- Both moment bounds, with a single constant independent of the
geometry and the report strength. -/
structure Uniform (p C : ℝ) : Prop where
  nonneg : 0 ≤ C
  moving : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
    {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
    (D : Plan T site m τ) (S : Low.Stop T) {a u : ℝ} (I : Mark R),
    (D.family S).Input p (Lift.test (I.label s w)) a u →
      S.chance.tree.moment p ((D.scores S).moving I) ≤ C * u
  phase : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
    {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
    (D : Plan T site m τ) (S : Low.Stop T) {b : ℝ}, 0 ≤ b →
    (∀ ξ, Static ((D.family S).F ξ) b) → ∀ k : Level R,
      S.chance.tree.moment p ((D.scores S).phase k) ≤ C * b * ((2:ℝ)^k.val)^(-(1/32):ℝ)

theorem uniform (r : ℕ) (hr : 1 ≤ r) : ∃ C, Uniform (4*r) C := by
  obtain ⟨A,hA,h₁⟩ := Low.ActiveFamily.exists_bound r hr
  obtain ⟨B,hB,h₂⟩ := Low.phaseCharge_moment r hr (show (0:ℝ)<1/4 by norm_num) 4
  refine ⟨A + 2*B,by positivity,?_,?_⟩
  · intro Ω _ μ s w τ K R m T site D S a u I H
    exact (h₁ H D.active).trans (mul_le_mul_of_nonneg_right (by linarith) H.bound)
  · intro Ω _ μ s w τ K R m T site D S b hb hS k
    have hk := first_level k
    let u := b * ((2:ℝ)^k.val)^(-(1/32):ℝ)
    have hu : 0 ≤ u := by unfold u; positivity
    have hv := h₂ S.chance.tree_regular S.chance.is_noise (D.family_four S)
      (D.family S).known (D.family S).same (Cut.faceCell Cut.slabHeight k.val)
      hu hu (fun ξ => (hS ξ).two _ hk) (fun ξ => (hS ξ).triple_le hb _ hk)
    refine hv.trans ?_
    rw [mul_assoc]
    change B * (u+u) ≤ (A+2*B)*u
    linarith only [mul_nonneg hA hu]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
