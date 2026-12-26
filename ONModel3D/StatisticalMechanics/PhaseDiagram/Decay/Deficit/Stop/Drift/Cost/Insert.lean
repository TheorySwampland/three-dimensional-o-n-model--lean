module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Base

/-! Each of the two marked insertions into the stacked noise. On the same side
the correction is square-summable. On the opposite side the low decomposition provides
the summed fourth-norm gain. See positive/insert.md (2)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

/-- The single homogeneous correction in an ordered pair. -/
def correction (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (d : ℕ)
    (M : Fin K → Record K → Form ↥(slab s w R)) : PairStream ↥(slab s w R) K :=
  fun j ξ => Pair.single d (M j ξ) (T.pairSeries Q j ξ)

theorem same_stack (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      ∀ {M : Fin K → Record K → Form ↥(slab s w R)}
        {U : Record K → Fin K → (Fin d → ↥(slab s w R)) → ℝ} {z : ℝ}, 0 ≤ z →
      (∀ j ξ, Natural (M j ξ)) → (∀ j : Fin K, ∀ ξ, j.val < S.time ξ → U ξ j = Pair.atom d (M j ξ)) →
      (∀ ξ, Lift.MarkedColumns fun I => sheet site m I (U ξ)) →
      (∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ => norm 2 (sheet site m (I.label s w) (U ξ)))) →
      Stacked S site m J Λ p δ B (D * price Λ * z * (C*C)) (correction T Q d M) := by
  obtain ⟨D,hD,h₀⟩ := Lift.norm_pulse_add hA d (by omega)
  refine ⟨D*72,by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h {M U z} hz hM hU hm hZ I I' => ?_⟩
  obtain ⟨b,hb⟩ := h.majorants.base P.tame
  have hp := Lift.price_pos Λ
  have hB := h.provisional_nonneg
  have hs := hb.combined h.layout h.moment h.common hB (by positivity : (0:ℝ) ≤ 8*z)
    (LowSplit.dynamic_one h.layout h.one h.provisional hz)
    ((hZ I).mono hB (by linarith)) I'
  refine Two.mono ((hs.scale h.positive (by positivity : 0 ≤ D*price Λ)).le h.positive.le
    (fun _ => norm_nonneg _ _) ?_) hB (le_of_eq (by ring))
  intro ξ
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hn := LowSplit.new_of_one (X := fun I ξ => sheet site m I (U ξ)) h.layout hd hm hZ ξ
  have hη := (hb.weak_one h.layout h.positive h.common hB I').nonneg ξ
  change norm 4 (stacked S site m J Λ I I' (correction T Q d M) ξ) ≤ _
  rw [← carry_pulse]
  refine h₀ hΛ h.layout.rank site m (I.label s w)
    (carry_adds hM (T.natural_pair Q) hU ξ) (carry_symmetric (T.natural_pair Q) ξ)
    hn le_rfl hη (hb.bands P.tame h.layout (by linarith [h.layout.reserve]) I' ξ)
    (hb.main P.tame I I' ξ)

theorem reverse_stack (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      ∀ {ι : Type} [Fintype ι] {z : ℝ}, 0 ≤ z → (∀ I, P.Package ℓ d I ι z) →
      Stacked S site m J Λ p δ B (D * price Λ * z * (C*C))
        (fun j ξ x y => correction T Q d (T.reports Q) j ξ y x) := by
  obtain ⟨D,hD,h₀⟩ := Lift.norm_reverse_add hA d (by omega)
  refine ⟨D*9,by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h {ι} _ {z} hz U I' I => ?_⟩
  obtain ⟨b,hb⟩ := h.majorants.base P.tame
  have hp := Lift.price_pos Λ
  have hB := h.provisional_nonneg
  have hs := hb.combined h.layout h.moment h.common hB hz (U I).plain (U I).localCost I'
  refine Two.mono ((hs.swap.scale h.positive (by positivity : 0 ≤ D*price Λ)).le h.positive.le
    (fun _ => norm_nonneg _ _) ?_) hB (le_of_eq (by ring))
  intro ξ
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hη := (hb.weak_one h.layout h.positive h.common hB I').nonneg ξ
  change norm 4 (stacked S site m J Λ I' I
    (fun j ξ x y => correction T Q d (T.reports Q) j ξ y x) ξ) ≤ _
  rw [← carry_reverse]
  refine h₀ hΛ h.layout.rank site m (I.label s w)
    (carry_adds (T.natural_reports Q) (T.natural_pair Q) (U := S.reported Q d)
      (fun _ _ hl => S.reported_live hl d) ξ)
    (carry_symmetric (T.natural_pair Q) ξ)
    ((U I).control.sum ξ) ((U I).control.parts.norm_le true ξ) hη
    (hb.bands P.tame h.layout (by linarith [h.layout.reserve]) I' ξ) (hb.main P.tame I I' ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
