module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Known
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Moving
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Factor

/-! The interface of the three decompositions. It retains the smaller cost when
the raw report gain is small, and permits a sharper bound on any moving part. See
positive/pinch.md (8), positive/single.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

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

namespace LowSplit

/-- Refine every deterministic cut by its prefixes at the end of the observation horizon. -/
def clock := Cut.refined (Cut.divide P.step (Lift.height Λ)) K

/-- Exponent for the fixed cuts of the static matrix. -/
def rate : ℝ := 1/64

/-- Exponent available in a large-rank window. -/
def power : ℝ := 5 * 10^7

/-- Interpolation parameter for a single or a double insertion. -/
def fractionPower : ℝ := 1/10^7

/-- Cost of either of the first two parts taken together. -/
def price (z : ℝ) : ℝ := Lift.phasePrice P.l a + 8*z

/-- One full decomposition, including the mark costs, with the extra gain required when
the coefficient is inserted twice. -/
structure Package (ℓ d : ℕ) (I : Mark R) (ι : Type) [Fintype ι] (c : ℝ) where
  unmarked : Record K → ℝ
  marked : Record K → ℝ
  plain : One S.chance.tree p δ B c (none : Mark R) unmarked
  localCost : One S.chance.tree p δ B c I marked
  control : Lift.Control S.chance.tree P.clock rate power site m Λ ℓ (I.label s w)
    (S.reported Q d) unmarked marked ι
  twin : 2 ≤ d → control.parts.Twin

/-- Prices for the moving parts, optionally smaller than the threshold used in the split. -/
structure Charges (z : ℝ) : Prop where
  rest : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ =>
    √P.l * Low.gapRest (P.flow ξ) (P.g ξ) (fun j => (P.step.symm j).1) P.start
      (test (I.label s w)) + Low.errOne (P.flow ξ) m (Low.maskOne site m (P.δ₁ ξ)) P.l P.N (test (I.label s w)))
  moving : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ =>
    √P.l * Low.gapThree (P.flow ξ) P.start (test (I.label s w)) +
      Low.errTwo (P.flow ξ) m (Low.maskTwo site m (P.δ₂ ξ)) P.l P.N (test (I.label s w)))
  third : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ =>
    norm 2 (sheet site m (I.label s w) (S.reported Q 3 ξ)))

theorem charges (h : LowBounds S Q site m Λ p δ B a) : P.Charges a :=
  ⟨P.rest,P.moving,h.third⟩

theorem price_le (ha : 0 ≤ a) : P.price a ≤ 40*a := by
  have h : √P.l ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [P.small]⟩
  unfold price Lift.phasePrice
  nlinarith

variable {P} {ι : Type} [Fintype ι] {c c' : ℝ} {d : ℕ} {I : Mark R}

def Package.mono (U : P.Package ℓ d I ι c) (hB : 0 ≤ B) (h : c ≤ c') :
    P.Package ℓ d I ι c' :=
  ⟨U.unmarked,U.marked,U.plain.mono hB h,U.localCost.mono hB h,U.control,U.twin⟩

theorem Package.unmarked_le (U : P.Package ℓ d I ι c) (ξ : Record K) : U.unmarked ξ ≤ c := by
  have h : U.unmarked ξ ≤ c * 1^(δ/2) := U.plain.weak ξ
  simpa only [Real.one_rpow,mul_one] using h

theorem Package.norm_le (U : P.Package ℓ d I ι c) (hp : 0 ≤ p) :
    One S.chance.tree p δ B c I (fun ξ =>
      norm 4 (sheet site m (I.label s w) (S.reported Q d ξ))) :=
  U.localCost.le hp (fun _ => norm_nonneg _ _) fun ξ => U.control.parts.norm_le true ξ

end LowSplit

namespace Layout

open LowSplit (rate power fractionPower)

theorem large (h : Layout Λ J ℓ δ) : 10^11 ≤ Λ.A :=
  h.reserve.trans (mul_le_of_le_one_right Λ.A_nonneg (by linarith [h.small]))

theorem moving (h : Layout Λ J ℓ δ) : 4 * power ≤ Λ.A/2 * (δ/2) := by
  unfold LowSplit.power
  linarith [h.reserve]

theorem older (h : Layout Λ J ℓ δ) : 2 * power ≤ Λ.A/2 * (δ/4) := by
  linarith [h.moving]

theorem price (h : Layout Λ J ℓ δ) : 2 * (4:ℝ)^(δ/2) ≤ 8 := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by linarith [h.small] : δ/2 ≤ 1)
  rw [Real.rpow_one] at h₁
  linarith

theorem speed {d : ℕ} (hd : d ≤ 6) : ((d:ℝ)+3)/2 ≤ fractionPower * power := by
  have h₁ : (d:ℝ) ≤ 6 := by exact_mod_cast hd
  unfold fractionPower LowSplit.power
  linarith

end Layout

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
