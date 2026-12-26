module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Mixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Variation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The mixed remainder as one divided variation on the stopped law. Its whole cost has
an extra small factor, the bound on the raw signal. No individual bound going to zero with
the phase width is assumed for the extra signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop

open MeasureTheory Matrix Finset Schatten Endpoint
open Report (Record Known Same)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
  (S : Stop T)

/-- The absolute mean of the extra signal, up to the stop. -/
def shiftSize (v : Fin K → Record K → Ω → ℝ) (k : Fin K) (ξ : Record K) : ℝ :=
  upTo (S.time ξ) k (T.mean k.val ξ fun ω => |v k ξ ω|)

theorem shiftSize_known {v : Fin K → Record K → Ω → ℝ}
    (hs : ∀ k ξ ω, T.signal k ξ ω = T.raw k ξ ω + v k ξ ω) (k : Fin K) :
    Known k.val (S.shiftSize v k) := by
  intro ξ ξ' h
  have h1 : v k ξ = v k ξ' := by
    funext ω
    have h2 := T.signal_known k ω ξ ξ' h
    change T.signal k ξ ω = T.signal k ξ' ω at h2
    have h3 : T.raw k ξ ω = T.raw k ξ' ω := T.raw_known k ω ξ ξ' h
    rw [hs, hs, h3] at h2
    exact add_left_cancel h2
  simp only [shiftSize, upTo, S.known _ ξ ξ' h, mean_known T h, h1]

/-- The mixed part of the actual pair step as a single term on the endpoint space. -/
theorem mixed_term_whole {A : ℝ} (hA : 1 ≤ A) (J : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (B : ℝ) (L R : ℕ) (H : V → ℕ) {u : ℝ} (hu : 0 < u) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
      (S : Stop T) {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ} {g : ℝ},
      (∀ k ξ, Walk.Tame μ (v k ξ)) → (∀ k ξ ω, T.signal k ξ ω = T.raw k ξ ω + v k ξ ω) →
      (∀ k ξ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
      (∀ x, Walk.Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) →
      (∀ k : Fin K, ∀ ξ, k.val < S.time ξ → T.wide k.val ξ (fun _ => 1) ≤ W) →
      ∀ (site : Fin K → V) (m : ℕ) (I I' : Option (Set V))
        {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M)) {θ c₀ γ : ℝ},
        0 ≤ θ → θ ≤ 1 → 1 ≤ c₀ → γ ≤ 1/2 →
        ∃ D : Cut.Term S.chance.tree K (Cell J K V) (Cell J K V) fixed θ c₀ γ,
          (∀ ξ, D.size ξ (range K) ≤ D.full ξ) ∧
          (∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
            D.drift k ξ = raise Report.final (labelWeight site m B L R H u I)
              (labelWeight site m B L R H u I') Report.table k
                (fun a b => T.mixedTable Q k ξ a b (v k ξ))) ∧
          ∀ ξ, D.full ξ ≤ C * g * (K*g^2 + ∑ k, S.shiftSize v k ξ ^ 2) := by
  obtain ⟨D,hD,h⟩ := Walk.mixed_raised hA J B L R H hu
  let C := D * (1 + W)
  have hC : 0 ≤ C := by positivity
  refine ⟨C * 2, by positivity, fun {Ω} _ {μ K T} S {Q v g} hv hs hg hg0 hg1 hQ hQA hw
    site m I I' {G} fixed {θ c₀ γ} hθ hθ1 hc hγ => ?_⟩
  let x (j : ℕ) (ξ : Record K) := if hj : j < K then
    C * g * (g + S.shiftSize v ⟨j,hj⟩ ξ)^2 else 0
  let Z (j : ℕ) (ξ : Record K) : Matrix (Cell J K V) (Cell J K V) ℝ :=
    if hj : j < K then if j < S.time ξ then
      raise Report.final (labelWeight site m B L R H u I) (labelWeight site m B L R H u I')
        Report.table j (fun a b => T.mixedTable Q ⟨j,hj⟩ ξ a b (v ⟨j,hj⟩ ξ)) else 0 else 0
  have hx (j : ℕ) (ξ : Record K) : 0 ≤ x j ξ := by simp only [x]; split_ifs <;> positivity
  have hk (j : ℕ) (hj : j < K) : S.chance.tree.Known j (x j) := by
    intro ξ ξ' h1
    simp only [x, hj, dite_true, S.shiftSize_known hs ⟨j,hj⟩ ξ ξ' h1]
  have hz (j : ℕ) (hj : j < K) (ξ : Record K) : norm 4 (Z j ξ) ≤ x j ξ := by
    let k : Fin K := ⟨j,hj⟩
    by_cases h1 : j < S.time ξ
    · have h2 := h T k ξ (hv k ξ) (hs k ξ) (hg k ξ) hg0 hg1 hQ hQA (S.good ξ k h1).1
        (S.good ξ k h1).2.1 (S.small ξ k h1) site m I I'
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (hw k ξ h1)) (show 0 ≤ g *
        (g + T.mean j ξ (fun ω => |v k ξ ω|))^2 by positivity)
      simp only [Z, x, hj, dite_true, h1, ite_true, shiftSize, upTo]
      exact h2.trans ((mul_le_mul_of_nonneg_left h3 hD).trans_eq (by simp only [C, k]; ring))
    · simp only [Z, hj, dite_true, h1, ite_false, Schatten.norm_zero (show (1:ℝ) < 4 by norm_num)]
      exact hx j ξ
  refine ⟨Cut.variationTerm fixed hθ hθ1 hc hγ Z hx hk hz, fun _ => le_rfl, fun k ξ hl => ?_, fun ξ => ?_⟩
  · change Z k ξ = _
    simp only [Z, k.isLt, dite_true, Fin.eta, hl, ite_true]
  · change ∑ j ∈ range K, x j ξ ≤ _
    rw [← Fin.sum_univ_eq_sum_range (fun j => x j ξ) K]
    have h1 (k : Fin K) : x k ξ ≤ C*2*g * (g^2 + S.shiftSize v k ξ ^ 2) := by
      simp only [x, k.isLt, dite_true, Fin.eta]
      have h2 : (g + S.shiftSize v k ξ)^2 ≤ 2 * (g^2 + S.shiftSize v k ξ ^ 2) := by
        nlinarith [sq_nonneg (g - S.shiftSize v k ξ)]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C*g)).trans_eq (by ring)
    refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The mixed part of the actual pair step as a single term on the endpoint space. -/
theorem mixed_term {A : ℝ} (hA : 1 ≤ A) (J : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (B : ℝ) (L R : ℕ) (H : V → ℕ) {u : ℝ} (hu : 0 < u) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
      (S : Stop T) {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ} {g : ℝ},
      (∀ k ξ, Walk.Tame μ (v k ξ)) → (∀ k ξ ω, T.signal k ξ ω = T.raw k ξ ω + v k ξ ω) →
      (∀ k ξ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
      (∀ x, Walk.Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) →
      (∀ k : Fin K, ∀ ξ, k.val < S.time ξ → T.wide k.val ξ (fun _ => 1) ≤ W) →
      ∀ (site : Fin K → V) (m : ℕ) (I I' : Option (Set V))
        {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M)) {θ c₀ γ : ℝ},
        0 ≤ θ → θ ≤ 1 → 1 ≤ c₀ → γ ≤ 1/2 →
        ∃ D : Cut.Term S.chance.tree K (Cell J K V) (Cell J K V) fixed θ c₀ γ,
          (∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
            D.drift k ξ = raise Report.final (labelWeight site m B L R H u I)
              (labelWeight site m B L R H u I') Report.table k
                (fun a b => T.mixedTable Q k ξ a b (v k ξ))) ∧
          ∀ ξ, D.full ξ ≤ C * g * (K*g^2 + ∑ k, S.shiftSize v k ξ ^ 2) := by
  obtain ⟨C,hC,h⟩ := mixed_term_whole hA J B L R H hu hW
  refine ⟨C,hC,fun {Ω} _ {μ K T} S {Q v g} hv hs hg hg0 hg1 hQ hQA hw
    site m I I' {G} fixed {θ c₀ γ} hθ hθ1 hc hγ => ?_⟩
  obtain ⟨D,_,h₁,h₂⟩ := h S hv hs hg hg0 hg1 hQ hQA hw site m I I' fixed hθ hθ1 hc hγ
  exact ⟨D,h₁,h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop
end
