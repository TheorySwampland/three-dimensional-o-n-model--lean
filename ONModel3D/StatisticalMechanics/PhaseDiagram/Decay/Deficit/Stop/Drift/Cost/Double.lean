module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Single

/-! The squared low coefficients in the drift. The old label or exactly one new
label pays the strong marked price. See positive/insert.md (8), (9). -/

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

theorem Base.full {b : Mark R → Record K → ℝ} (h : Base S Q site m J Λ p δ B C b)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hδ : 0 ≤ δ) (I' : Mark R) (ξ : Record K) :
    Lift.Cover (fun j : Fin K => Lift.cellRows site m J Λ none j
      (carry S site m J Λ (I'.label s w) (fun j ξ => value (T.pairSeries Q j ξ)) ξ j))
      (Base.weak C δ b I' ξ) := by
  have h₁ : b none ξ ≤ C * 1^(δ/2) := (h.one none).weak ξ
  rw [Real.one_rpow,mul_one] at h₁
  have h₂ := (h.one I').nonneg ξ
  refine (h.main hQ none I' ξ).mono ((mul_le_mul_of_nonneg_right h₁ h₂).trans ?_)
  have h₃ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (show 0 ≤ δ/2 by positivity)
  exact le_mul_of_one_le_left (mul_nonneg (((h.one none).nonneg ξ).trans h₁) h₂)
    (by linarith : 1 ≤ 2*(4:ℝ)^(δ/2))

theorem carry_twin (I' : Mark R) {j : Fin K} {ξ : Record K} (hj : j.val < S.time ξ) (d : ℕ) :
    Lift.Adds (Lift.square (S.reported Q d ξ j))
      (carry S site m J Λ (I'.label s w) (fun j ξ => value (T.pairSeries Q j ξ)) ξ j)
      (carry S site m J Λ (I'.label s w)
        (fun j ξ => Pair.twin d (T.reports Q j ξ) (T.pairSeries Q j ξ)) ξ j) := by
  rw [S.reported_live hj]
  unfold carry
  simp only [hj,ite_true]
  exact Lift.adds_twin (T.natural_reports Q j ξ) (T.natural_pair Q j ξ) d Report.table
    (Lift.column site m J Λ (I'.label s w) j)

theorem charged_double (hA : 1 ≤ A) (d : ℕ) [NeZero d] [NeZero (d+d)] (hd : 2 ≤ d)
    (hd' : d+d ≤ 6) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      ∀ {ι : Type} [Fintype ι] (I I' : Mark R), P.Package ℓ d I ι (40*a) →
      Charged P J I I' (Lift.twinCount d (Fintype.card ι)) (D*price Λ)
        (((d+d).choose d : ℝ)*80*(9*(40*a)*(C*C)))
        (fun j ξ => Pair.twin d (T.reports Q j ξ) (T.pairSeries Q j ξ)) := by
  obtain ⟨D,hD,h₀⟩ := Lift.paid_double hA d hd'
  refine ⟨D,hD,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h {ι} _ I I' U => ?_⟩
  obtain ⟨b,hb⟩ := h.majorants.base P.tame
  have ha := h.nonneg
  have hp := h.layout.moving
  have he : LowSplit.power ≤ Λ.A/2 * (δ/2) := by
    unfold LowSplit.power at *
    linarith
  let G := carry S site m J Λ (I'.label s w) fun j ξ => value (T.pairSeries Q j ξ)
  let F := carry S site m J Λ (I'.label s w)
    fun j ξ => Pair.twin d (T.reports Q j ξ) (T.pairSeries Q j ξ)
  have h₁ := h₀ hΛ h.layout.rank (by norm_num [fractionPower] : 0 ≤ fractionPower)
    (by norm_num [fractionPower]) (Layout.speed hd') (by norm_num [rate] : rate ≤ 1/2)
    (τ := S.time) (G := G) (F := F) U.control.parts (U.twin hd)
    (fun _ _ hj => carry_twin I' hj d)
    (carry_symmetric (T.natural_pair Q)) (fun j =>
      carry_known (fun k ξ ξ' hk => congrArg Pair.value (known_pairSeries T Q k ξ ξ' hk)) j)
    (hb.bands P.tame h.layout he I') (hb.full P.tame h.layout.positive.le I')
    (hb.main P.tame I I')
  have h₂ := hb.combined h.layout h.moment h.common h.provisional_nonneg
    (by positivity : 0 ≤ 40*a) U.plain U.localCost I'
  have h₃ := h₂.scale h.positive (by positivity : 0 ≤ ((d+d).choose d:ℝ)*80)
  refine ⟨_,Two.le h₃ h.positive.le h₁.nonneg ?_,h₁.congr (fun j ξ hj => ?_) fun _ => le_rfl⟩
  · intro ξ
    have h₄ : ((d+d).choose d:ℝ)*2*U.unmarked ξ ≤ ((d+d).choose d:ℝ)*80 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [U.unmarked_le ξ,h.small]) (by positivity)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₄ (h₂.nonneg ξ))
  · unfold F
    rw [carry_block,ite_eq_left hj]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
