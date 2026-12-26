module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Strong.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Panel

/-! The actual low decomposition and the sharper moving charges when the
report strength is small. The family fields stay unmasked, as required by
the identities for the responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {c : ℝ}
  (H : D.Estimate S p δ B a b c)
include H

variable {A v z : ℝ} {L : ℕ} {hp : 0 < p}

theorem moving_le (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (hz : √(4*τ) * (9*(a/100)) + c ≤ z) (I : Mark R) :
    One S.chance.tree p δ B z I (fun ξ =>
      √(4*τ) * Low.gapThree ((D.family S).F ξ) D.start (Lift.test (I.label s w)) +
        (D.family S).err₂ (Lift.test (I.label s w)) ξ) :=
  (((H.three hB I).scale hp (Real.sqrt_nonneg _)).add H.order (H.second I)).mono H.lower hz

theorem rest_le (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (hz : √(4*τ) * (9*(a/100)) + c ≤ z) (I : Mark R) :
    One S.chance.tree p δ B z I (fun ξ =>
      √(4*τ) * Low.gapRest ((D.family S).F ξ) (D.g S ξ) (fun k => (D.step.symm k).1)
        D.start (Lift.test (I.label s w)) + (D.family S).err₁ (Lift.test (I.label s w)) ξ) := by
  have he : (fun k => (D.step.symm k).1) = site := (funext D.read).symm
  rw [he]
  exact (((H.rest hB I).scale hp (Real.sqrt_nonneg _)).add H.order (H.first I)).mono H.lower hz

theorem price_le : √(4*τ) * (9*(a/100)) + c ≤ a := by
  have h₁ : √(4*τ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [D.small]⟩
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 9*(a/100) by linarith [H.pos])
  linarith [H.initial,H.error,H.pos]

theorem split (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v) (hz : √(4*τ) * (9*(a/100)) + c ≤ z)
    (h₃ : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ =>
      norm 2 (Lift.sheet site m (I.label s w) (S.reported D.Q 3 ξ)))) :
    ∃ P : LowSplit S D.Q site m (Slice.slabScale s w R hA hL hv) p δ B a,
      P.l = 4*τ ∧ P.Charges z := by
  let P : LowSplit S D.Q site m (Slice.slabScale s w R hA hL hv) p δ B a :=
    { tame := D.tame
      pair := D.Z₂
      triple := D.Z₃
      step := D.step
      start := D.start
      g := D.g S
      δ₁ := (D.family S).δ₁
      δ₂ := (D.family S).δ₂
      l := 4*τ
      N := Fintype.card ↥(slab s w R)
      family := (D.family S).law
      known := D.known_g S
      gain := D.g_sq S
      nonneg := by linarith [D.nonneg]
      small := (D.family S).small
      ordered := D.ordered
      label := D.label
      monotone := D.monotone
      phase := fun ξ _ hk => H.phase ξ hk
      static := H.static_three
      rest := H.rest_le hB H.price_le
      moving := H.moving_le hB H.price_le }
  exact ⟨P,rfl,H.rest_le hB hz,H.moving_le hB hz,h₃⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate
end
