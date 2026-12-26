module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Blank

/-! The one-step multiplier estimate for a general corrected table evaluated against a
blank entry. -/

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


def multiplier (D : ℝ) {V : Type} (Λ : Scale V) (δ C : ℝ) := D * Lift.price Λ * (4^(δ/2) * C)

/-- The insertion estimate at one degree for a general old table. -/
def Step (A : ℝ) (d : ℕ) (D : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
    {T : Walk μ K} {S : Low.Stop T} {s w u δ C : ℝ}
    {Λ : Scale ↥(slab s w R)} {k : Fin K} {ξ : Record K} {a : Mark R → ℝ}
    (B : Column S ↥(slab s w R)), Λ.A = A → Layout Λ J ℓ δ →
    Snapshot T B.Q B.site m J Λ k ξ δ C a → ∀ hu : 0 < u, u ≤ 1 →
    ∀ (F : Pair.Form ↥(slab s w R)) (c : ℝ), Pair.Natural F →
    price B.site m J (atRadius Λ hu) k a F c →
    price B.site m J (atRadius Λ hu) k a
      (Pair.piece true d (T.responses B.Q k ξ (B.v k ξ)) * F)
      (multiplier D (atRadius Λ hu) δ C * B.energy ξ k * c)

theorem multiplier_nonneg {D : ℝ} {V : Type} (hD : 0 ≤ D) (Λ : Scale V) (δ : ℝ)
    (hC : 0 ≤ C) : 0 ≤ multiplier D Λ δ C :=
  mul_nonneg (mul_nonneg hD (Lift.price_pos _).le) (by positivity)

theorem step (A : ℝ) (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D, 0 < D ∧ ∀ E ≥ D, Step A d E := by
  obtain ⟨D,hD,h⟩ := Lift.norm_cell_add hA d (hd.trans (by decide))
  refine ⟨12*D,by positivity,?_⟩
  intro E hE Ω _ μ K J m R ℓ T S s w u δ C Λ k ξ a B hΛ hr hs hu hu' F c hF hf
  have hC := (hs.nonneg _).trans hs.unmarked
  have hc := hf.1
  have h₀ := rank_enlarge hr.rank hu hu'
  have h₁ := hs.lowGain hr hd (B.hv k ξ) (e := B.energy ξ k) (Real.sqrt_nonneg _)
    (B.energy_sq ξ k).ge
  have he : ((d:ℝ)+3)/2 ≤ Λ.A/2 * (δ/2) := by
    have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
    linarith [hr.reserve]
  have hb := (Lift.marked_cellRows B.site m J (atRadius Λ hu) k (blank F)).of_marks
    h₀ hr.height hr.coord (div_nonneg hr.positive.le zero_le_two) he
    (η := c * C) fun U => (hf.2 U).trans
      ((mul_le_mul_of_nonneg_left (hs.weak U) hc).trans_eq (mul_assoc _ _ _).symm)
  have hp := multiplier_nonneg (le_trans (by positivity) hE) (atRadius Λ hu) δ hC
  have h₂ : 0 ≤ B.energy ξ k := Real.sqrt_nonneg _
  refine ⟨mul_nonneg (mul_nonneg hp h₂) hc,fun U => ?_⟩
  refine (h (Λ := atRadius Λ hu) hΛ h₀ B.site m k (U.label s w)
    (blank_adds (T.natural_responses _ _ _ _) hF d) (blank_natural hF) (h₁ U) hb (hf.2 U)).trans ?_
  have h₃ := Lift.price_pos (atRadius Λ hu)
  have h₄ := hs.nonneg U
  unfold multiplier
  linarith only [mul_le_mul_of_nonneg_right hE (show 0 ≤ Lift.price (atRadius Λ hu) *
    (4^(δ/2) * C * B.energy ξ k * c * a U) by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
