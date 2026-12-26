module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Rule

/-! The pure extra-signal remainder at a live observation. The cost starts at the square
of the signal norm without a bound on the maximal order. -/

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

theorem read_price (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hl : k.val < S.time ξ) (hu : 0 < u) (hv : Λ.v ≤ u) :
    price B.site m J (atRadius Λ hu) k a (T.readForm B.Q B.F k ξ) 1 := by
  have h₁ : blank (T.readForm B.Q B.F k ξ) = B.input ξ k := by
    funext x c
    rw [blank,T.read_blank B.hQ B.hF,input,ite_eq_left hl]
  refine ⟨zero_le_one,fun U => ?_⟩
  rw [one_mul,h₁]
  exact B.input_le hs hl hu hv U

theorem extra_price (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hl : k.val < S.time ξ) (hu : 0 < u) (hv : Λ.v ≤ u) {r : ℝ} (hr : 2 ≤ r) :
    price B.site m J (atRadius Λ hu) k a (T.extraForm B.Q B.F k ξ (B.v k ξ))
      (r * B.energy ξ k * 1) := by
  have h₁ : blank (T.extraForm B.Q B.F k ξ (B.v k ξ)) = B.extra ξ k := by
    funext x c
    rw [extra,Low.upTo_of_lt hl]
    exact T.extraForm_blank B.hQ B.hF (B.hv k ξ) x
  have he : 0 ≤ B.energy ξ k := Real.sqrt_nonneg _
  rw [mul_one]
  refine ⟨mul_nonneg (zero_le_two.trans hr) he,fun U => ?_⟩
  rw [h₁]
  exact (cell_enlarge hu hv _ _).trans ((B.extra_le hs hl U).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr he) (hs.nonneg _)))

theorem extra_natural (k : Fin K) (ξ : Record K) :
    Pair.Natural (T.extraForm B.Q B.F k ξ (B.v k ξ)) :=
  (T.natural_read B.Q (fun ω => B.v k ξ ω * B.F ω) k.val ξ).sub
    ((Pair.natural_scalar (T.mean k.val ξ (B.v k ξ))).mul (T.natural_read B.Q B.F k.val ξ))

theorem pure_le {D A : ℝ} (hrule : Rule A D) (hΛ : Λ.A = A) (hr : Layout Λ J ℓ δ)
    (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a) (hl : k.val < S.time ξ)
    (hC : 1 ≤ C) (hu : 0 < u) (hu' : u ≤ 1) (hv : Λ.v ≤ u)
    (hm : multiplier D (atRadius Λ hu) δ C * B.energy ξ k ≤ 1/10000)
    (U : Mark R) :
    norm 4 (Lift.cellRows B.site m J (atRadius Λ hu) (U.label s w) k (B.pure ξ k)) ≤
      10000 * (multiplier D (atRadius Λ hu) δ C * B.energy ξ k)^2 * a U := by
  have h₀ (x y : Entry ↥(slab s w R)) : T.responses B.Q k ξ (B.v k ξ) x y ∅ = 0 :=
    slope_empty ((Walk.moments_empty _ _ _).trans (Walk.mean_one hs.mass)) (Walk.moments_empty _ _ _)
  have h₂ := hrule.two_le hr hu hu' hC
  have h₃ := (hrule.price B hΛ hr hs hC hu hu').residual
    (T.natural_responses B.Q k ξ _) h₀ (T.natural_read B.Q B.F k ξ)
    (B.extra_natural k ξ) (Low.strength_le (S.small ξ k hl))
    (mul_nonneg (zero_le_two.trans h₂) (Real.sqrt_nonneg _)) hm zero_le_one
    (B.read_price hs hl hu hv) (B.extra_price hs hl hu hv h₂)
  rw [mul_one] at h₃
  exact h₃.2 U

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
