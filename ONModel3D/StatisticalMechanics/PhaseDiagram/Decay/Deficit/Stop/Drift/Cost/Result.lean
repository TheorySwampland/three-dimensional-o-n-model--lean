module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Divide

/-! The full low insertion estimate for the paired observation, work/deficit.md
16b, positive/insert.md (4), (8), (9). The noise remainder is bounded before assuming a
bound for the noise. The same constants serve the entire prefix and all divisions of
the actual discrete drift, including the two remainders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

/-- All insertion constants are chosen before the volume and order. Only the mixed
remainder needs a further constant depending on the lattice radius, order and weight
radius. It is uniform in the position and width of the slab. -/
theorem insert_cost {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D C₀ : ℝ, 1 ≤ D ∧ 0 < C₀ ∧ ∀ (R J : ℕ) {y : ℝ}, 0 < y → ∃ X ≥ 0,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m ℓ : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a b : ℝ}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
      {act : ℕ → Record K → Prop},
      Λ.A = A → Λ.v = y → Layout Λ J ℓ δ →
      2 ≤ p → 100 ≤ p*δ → 1 ≤ B → 0 ≤ a → D * Lift.price Λ * a ≤ 1 →
      0 ≤ E → Lift.price Λ * E ≤ a → K ≤ m^2 → 0 < m →
      (∀ ξ, ∑ j : Fin K with j.val < S.time ξ, T.mean j.val ξ (fun ω => v j ξ ω^2) ≤ E^2) →
      (∀ j ξ, Walk.Tame μ (v j ξ)) →
      (∀ j ξ ω, T.signal j ξ ω = T.raw j ξ ω + v j ξ ω) →
      (∀ j ξ ω, T.raw j ξ ω = g j ξ * Q (site j) ω) →
      (∀ x ω, |Q x ω| ≤ 1) →
      (∀ j : Fin K, ∀ ξ, j.val < S.time ξ → T.wide j.val ξ (fun _ => 1) ≤ 2) →
      (∀ j ξ ω, |T.raw j ξ ω| ≤ b) → 0 ≤ b → b ≤ 1 →
      X*b*((K:ℝ)*b^2 + E^2) ≤ a * ((R:ℝ)+1)^(-2*δ) →
      (∀ j < K, ∀ ξ, j < S.time ξ ↔ live act j ξ) →
      Majorants S Q site m J Λ p δ B C → LowBounds S Q site m Λ p δ B a →
      LowerBound S Q site m J Λ g p δ B (D * Lift.price Λ * a) ∧
        (HeatBound S Q site m J Λ p δ B C →
          DriftBound S Q site m J Λ act p δ B (D * Lift.price Λ * a) (1/10^10) C₀) := by
  obtain ⟨D₁,h₁,r₁⟩ := lower_stack hA hC
  obtain ⟨D₂,h₂,r₂⟩ := prepare hA hC
  obtain ⟨D₃,L,h₃,hL,r₃⟩ := charged_rest hA hC
  obtain ⟨C₀,l,hC₀,hl,r₄⟩ := charged_divide
  let D := 1 + D₁ + D₂ + D₃ + l * D₃ * L
  have h₄ : 0 ≤ l * D₃ * L := by positivity
  have hD : 1 ≤ D := by unfold D; linarith
  refine ⟨D,C₀,hD,hC₀,fun R J {y} hy => ?_⟩
  obtain ⟨X,hX,r₅⟩ := r₃ R J hy
  refine ⟨X,hX,fun {Ω} _ {μ K m ℓ T S s w Q site Λ p δ B E a b v g act}
    hΛ hy' hr hp hδ hB ha hsmall hE hbudget hK hm he hv hs hraw hQ hw hb hb₀ hb₁ hx ht hM hlow => ?_⟩
  obtain ⟨P⟩ := hlow.split
  have hP := hr.rank.one_le_price
  have ha' : a ≤ 1 :=
    (le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le hD hP)).trans hsmall
  have h : Inputs P J ℓ v g C E :=
    ⟨hr,hK,hm,hp,hδ,hB,hC,ha,ha',hE,hbudget,P.charges hlow,hM,hv,hs,hraw,he⟩
  have h₅ (t : ℝ) (hh : t ≤ D) : t * Lift.price Λ * a ≤ D * Lift.price Λ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Lift.price_pos Λ).le) ha
  refine ⟨fun I I' => (r₁ hΛ h I I').mono h.provisional_nonneg
    (h₅ D₁ (by unfold D; linarith)),fun hH => ?_⟩
  have hY := r₂ hΛ h ((h₅ D₂ (by unfold D; linarith)).trans hsmall) hH
  have h₆ : D₃*a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith : 0 ≤ D₃) hP) ha).trans
      ((h₅ D₃ (by unfold D; linarith)).trans hsmall)
  have h₇ := r₅ hΛ hy' h h₆ hQ hw hb hb₀ hb₁ hx hY
  have h₈ := r₄ h.positive (by positivity : 0 < D₃ * Lift.price Λ) ht h₇
  exact h₈.mono h.provisional_nonneg
    ((le_of_eq (by ring : _ = l * D₃ * L * Lift.price Λ * a)).trans
      (h₅ _ (by unfold D; linarith)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
