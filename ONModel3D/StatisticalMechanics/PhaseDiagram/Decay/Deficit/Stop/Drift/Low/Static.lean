module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Part

/-! The two static pieces with all their time and window estimates. The triple
has the stronger gain needed in the quadratic insertion. See positive/pinch.md (6), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
  (test unary binary sheet sites deadline fraction phase)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
  (Flow initialPhase initThree staticOne staticTwo restOne restTwo upTo upTo_of_lt upTo_of_ge)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B a : ℝ}
  (P : LowSplit S Q site m Λ p δ B a)

open Ladder.Lift (height size zone phasePrice Phase Piece TwinPiece)

private theorem marked_size {Y : Type} [Fintype Y] [DecidableEq Y] {f : Y → ↥(slab s w R)}
    {M : Fin m → Matrix ↥(slab s w R) Y ℝ} {θ : ℝ}
    (hr : Layout Λ J ℓ δ) (h : Lift.Pinched Λ f M a θ rate) (I : Mark R) :
    size f M (I.label s w) ≤ a * I.size^θ := by
  rcases I with _ | t
  · change size f M none ≤ a * 1^θ
    simpa using h.plain
  · have h₁ : t.region s w = zone Λ t.1.val t.2.val :=
      Tag.region_atLevel hr.height hr.coord t.cell_count t.2.isLt
    change size f M (some (t.region s w)) ≤ _
    rw [h₁]
    exact h.mark _ (hr.height.symm ▸ t.cell_count) _ t.2.isLt

theorem first_phase (hK : K ≤ m^2) (hm : 0 < m) :
    Phase site P.step S.time P.weight (unary _) id P.firstPhase Λ P.l a rate rate := by
  refine ⟨hK,hm,P.nonneg,P.weight_le,by norm_num [rate],by norm_num [rate],by norm_num [rate],
    by norm_num [rate],fun ξ => ?_⟩
  exact Lift.pinched_one (P.family.symmetric ξ) P.step P.start (P.g ξ) (P.phase ξ)

theorem second_phase (hr : Layout Λ J ℓ δ) (hK : K ≤ m^2) (hm : 0 < m) :
    Phase site P.step S.time P.weight (binary _) Prod.fst P.secondPhase Λ P.l a (9/20) rate := by
  refine ⟨hK,hm,P.nonneg,P.weight_le,by norm_num [rate],by norm_num [rate],by norm_num,
    by norm_num,fun ξ => ?_⟩
  refine Lift.pinched_two (P.flow ξ) m (by norm_num [rate]) ?_ (fun k hk c hc => ?_)
  · have h₁ : Low.startThree (P.flow ξ) (test none) ≤ a * 1^(9/20:ℝ) := P.static ξ none
    simpa only [Real.one_rpow,mul_one] using h₁
  · rw [hr.height] at hk
    rw [← Tag.region_atLevel hr.height hr.coord hk hc]
    exact P.static ξ (some (Tag.atLevel hk hc))

theorem first_piece (hr : Layout Λ J ℓ δ) (hK : K ≤ m^2) (hm : 0 < m) (I : Mark R) :
    Piece S.chance.tree P.clock rate power Λ ℓ (I.label s w) P.firstStatic
      (fun _ => phasePrice P.l a) (fun _ => phasePrice P.l a * I.size^δ) := by
  have h := P.first_phase hK hm
  refine h.piece hr.rank (by decide) P.firstStatic_marks P.firstStatic_known ?_ ?_
    I.size_pos I.size_le hr.positive.le ?_ fun ξ => marked_size hr (h.bound ξ) I
  · norm_num [rate]; linarith [hr.large]
  · unfold power rate; linarith [hr.large]
  · unfold rate; linarith [hr.small]

theorem second_piece (hr : Layout Λ J ℓ δ) (hK : K ≤ m^2) (hm : 0 < m) (I : Mark R) :
    Piece S.chance.tree P.clock rate power Λ ℓ (I.label s w) P.secondStatic
      (fun _ => phasePrice P.l a) (fun _ => phasePrice P.l a * I.size^δ) ∧
      TwinPiece Λ ℓ power (I.label s w) P.secondStatic
        (fun _ => phasePrice P.l a) (fun _ => phasePrice P.l a * I.size^δ) := by
  have h := P.second_phase hr hK hm
  refine ⟨h.piece hr.rank (by decide) P.secondStatic_marks P.secondStatic_known ?_ ?_
    I.size_pos I.size_le hr.positive.le ?_ (fun ξ => marked_size hr (h.bound ξ) I),
    h.twin hr.rank (by decide) P.secondStatic_marks ?_ I.size_pos I.size_le ?_
      (fun ξ => marked_size hr (h.bound ξ) I)⟩
  · norm_num [rate]; linarith [hr.large]
  · unfold power; linarith [hr.large]
  · linarith [hr.small]
  · unfold power; linarith [hr.large]
  · linarith [hr.small]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit
end
