module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Pulse

/-! Pointwise estimates of the low insertions into the observed column. The unmarked side
uses the gain in the localization windows. -/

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


theorem rank_enlarge (h : Lift.RankPlan Λ J ℓ) (hu : 0 < u) (hu' : u ≤ 1) :
    Lift.RankPlan (atRadius Λ hu) J ℓ :=
  ⟨h.height,hu',h.last,h.scale⟩

theorem layout_enlarge (h : Layout Λ J ℓ δ) (hu : 0 < u) (hu' : u ≤ 1) :
    Layout (atRadius Λ hu) J ℓ δ :=
  ⟨rank_enlarge h.rank hu hu',h.height,h.coord,h.first,h.last,h.positive,h.small,h.reserve⟩

namespace Column

variable (B : Column S ↥(slab s w R))

theorem input_le (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hl : k.val < S.time ξ) (hu : 0 < u) (hv : Λ.v ≤ u) (U : Mark R) :
    norm 4 (Lift.cellRows B.site m J (atRadius Λ hu) (U.label s w) k (B.input ξ k)) ≤ a U := by
  have h := B.plain_le hs B.hF zero_le_one
    (show T.mean k.val ξ (fun ω => B.F ω ^ 2) ≤ (1:ℝ)^2 by
      rw [one_pow]; exact Slice.mean_sq_one B.hF B.bounded hs.mass) U
  rw [one_mul] at h
  refine (cell_enlarge hu hv _ _).trans ?_
  rwa [show B.input ξ k = B.plain B.F ξ k by funext x c; rw [input,ite_eq_left hl]; rfl]

theorem input_bands (hr : Layout Λ J ℓ δ) (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hl : k.val < S.time ξ) (hu : 0 < u) (hu' : u ≤ 1) (hv : Λ.v ≤ u)
    {e : ℝ} (he : e ≤ Λ.A/2 * (δ/2)) :
    Lift.Bands (atRadius Λ hu) ℓ
      (fun I => Lift.cellRows B.site m J (atRadius Λ hu) I k (B.input ξ k))
      (2 * 4^(δ/2) * C) e :=
  (Lift.marked_cellRows _ _ _ _ _ _).of_marks (rank_enlarge hr.rank hu hu')
    hr.height hr.coord (div_nonneg hr.positive.le zero_le_two) he fun U =>
      (B.input_le hs hl hu hv U).trans (hs.weak U)

end Column

/-- Both locations of the original mark have the same price. -/
theorem correction_le {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D, 0 < D ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w u δ C : ℝ}
      {Λ : Scale ↥(slab s w R)} {k : Fin K} {ξ : Record K} {a : Mark R → ℝ}
      (B : Column S ↥(slab s w R)), Λ.A = A → Layout Λ J ℓ δ →
      Snapshot T B.Q B.site m J Λ k ξ δ C a → k.val < S.time ξ →
      ∀ hu : 0 < u, u ≤ 1 → Λ.v ≤ u → ∀ U : Mark R,
        norm 4 (Lift.cellRows B.site m J (atRadius Λ hu) (U.label s w) k
          (B.correction d ξ k)) ≤ D * Lift.price (atRadius Λ hu) *
            (4^(δ/2) * C * (B.energy ξ k * a U)) := by
  obtain ⟨D,hD,h⟩ := Lift.norm_cell_add hA d (hd.trans (by decide))
  refine ⟨12*D,by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w u δ C Λ k ξ a B hΛ hr hs hl hu hu' hv U
  have h₁ := hs.lowGain hr hd (B.hv k ξ) (e := B.energy ξ k) (Real.sqrt_nonneg _)
    (B.energy_sq ξ k).ge U
  have h₂ : B.reaction d ξ k = Pair.atom d (T.responses B.Q k ξ (B.v k ξ)) :=
    funext fun _ => Low.upTo_of_lt hl _
  have h₃ := B.adds_correction d k ξ
  rw [h₂] at h₃
  have he : ((d:ℝ)+3)/2 ≤ Λ.A/2 * (δ/2) := by
    have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
    linarith [hr.reserve]
  exact (h (Λ := atRadius Λ hu) hΛ (rank_enlarge hr.rank hu hu') B.site m k (U.label s w) h₃
    (B.input_symmetric ξ k) h₁ (B.input_bands hr hs hl hu hu' hv he)
    (B.input_le hs hl hu hv U)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
