module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Carry

/-! Marked prices for a low factor times a carried current table. The weak cost
on the old slots is uniform in the marks on the new factor. See positive/insert.md (2)–(4). -/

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

theorem one_times_old {U : Schatten.Tree (Record K)} {x x' y Y : Record K → ℝ}
    (hp : 2 ≤ p) (hc : 0 ≤ c) (hD : 0 ≤ D) (hx : One U p δ B c (none : Mark R) x)
    (hx' : One U p δ B c I x') (hy : One U p δ B D I' y) (hY : Two U p δ B D' I I' Y) :
    Two U p δ B (c*D'+c*D) I I' (fun ξ => x ξ * Y ξ + x' ξ * y ξ) := by
  have hp' : 0 < p := by linarith
  refine Two.add ((hY.scale hp' hc).le hp'.le
    (fun ξ => mul_nonneg (hx.nonneg ξ) (hY.nonneg ξ)) (fun ξ => ?_)) hp (hx'.mul hp' hc hD hy)
  have h₁ : x ξ ≤ c * 1^(δ/2) := hx.weak ξ
  rw [Real.one_rpow,mul_one] at h₁
  exact mul_le_mul_of_nonneg_right h₁ (hY.nonneg ξ)

/-- The current table and its common scalar prices, shared between all the marks. -/
structure Base (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ) (site : Fin K → ↥(slab s w R))
    (m J : ℕ) (Λ : Scale ↥(slab s w R)) (p δ B C : ℝ) (b : Mark R → Record K → ℝ) : Prop where
  one : ∀ I, One S.chance.tree p δ B C I (b I)
  cover : ∀ I I' : Mark R, ∀ ξ, Lift.Cover (current S Q site m J Λ (I.label s w) (I'.label s w) ξ)
    (b I ξ * b I' ξ)

theorem Majorants.base (h : Majorants S Q site m J Λ p δ B C)
    (hQ : ∀ x, Walk.Tame μ (Q x)) :
    ∃ b, Base S Q site m J Λ p δ B C b := by
  obtain ⟨b,hb,h'⟩ := h.current_cover hQ
  exact ⟨b,hb,h'⟩

namespace Base

variable {b : Mark R → Record K → ℝ} (h : Base S Q site m J Λ p δ B C b)

/-- Cost on old windows when the original mark is on the new low factor. -/
def weak (C δ : ℝ) (b : Mark R → Record K → ℝ) (I' : Mark R) (ξ : Record K) :=
  2 * 4^(δ/2) * (C * b I' ξ)

include h

theorem weak_one (hr : Layout Λ J ℓ δ) (hp : 0 < p) (hC : 0 ≤ C) (hB : 0 ≤ B) (I' : Mark R) :
    One S.chance.tree p δ B (8*(C*C)) I' (weak C δ b I') :=
  (((h.one I').scale hp hC).scale hp (by positivity : 0 ≤ 2*(4:ℝ)^(δ/2))).mono hB
    (mul_le_mul_of_nonneg_right hr.price (by positivity))

theorem dual (hp : 0 < p) (hC : 0 ≤ C) (I I' : Mark R) :
    Two S.chance.tree p δ B (C*C) I I' (fun ξ => b I ξ * b I' ξ) :=
  (h.one I).mul hp hC hC (h.one I')

theorem main (hQ : ∀ x, Walk.Tame μ (Q x)) (I I' : Mark R) (ξ : Record K) :
    Lift.Cover (fun j : Fin K => Lift.cellRows site m J Λ (I.label s w) j
      (carry S site m J Λ (I'.label s w) (fun j ξ => value (T.pairSeries Q j ξ)) ξ j))
      (b I ξ * b I' ξ) := by
  rw [carry_current hQ]
  exact h.cover I I' ξ

theorem bands (hQ : ∀ x, Walk.Tame μ (Q x)) (hr : Layout Λ J ℓ δ)
    {e : ℝ} (he : e ≤ Λ.A/2 * (δ/2)) (I' : Mark R) (ξ : Record K) (j : Fin K) :
    Lift.Bands Λ ℓ (fun I => Lift.cellRows site m J Λ I j
      (carry S site m J Λ (I'.label s w) (fun j ξ => value (T.pairSeries Q j ξ)) ξ j))
      (weak C δ b I' ξ) e := by
  have h₁ (I) := congrFun (carry_current (S := S) (ξ := ξ) (site := site) (m := m) (J := J)
    (Λ := Λ) (I' := I') (L' := I) hQ) j
  simp only [h₁]
  exact current_bands hr.rank hr.height hr.coord hr.positive.le he h.one h.cover I' ξ j

theorem combined (hr : Layout Λ J ℓ δ) (hp : 2 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : 0 ≤ c) {x x' : Record K → ℝ} (hx : One S.chance.tree p δ B c (none : Mark R) x)
    (hx' : One S.chance.tree p δ B c I x') (I' : Mark R) :
    Two S.chance.tree p δ B (9*c*(C*C)) I I'
      (fun ξ => x ξ * (b I ξ * b I' ξ) + x' ξ * weak C δ b I' ξ) := by
  have hp' : 0 < p := by linarith
  exact (one_times_old hp hc (by positivity : 0 ≤ 8*(C*C)) hx hx'
    (h.weak_one hr hp' hC hB I') (h.dual hp' hC I I')).mono hB (le_of_eq (by ring))

end Base

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
