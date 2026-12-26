module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Prior

/-! Feeding the low endpoint estimates back into the paired and scalar calculations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {b : ℝ}
local notation "γ" => One.rate P (unit i j ν R)
local notation "v" => P.keepDrift (signal i j _) (g K)
local notation "B₀" => H.scalar S

/-- The phase estimates with the gain in the observation strength. -/
def LowPrice (_H : Run r E F δ D τ) (S : Low.Stop E.board.T) (b : ℝ) : Prop :=
  ∃ X : Joint.LowSplit S E.board.Q P.site m E.board.Λ p δ b r.a,
    X.l = 4*τ ∧ X.Charges (r.moving τ)

theorem low (h : H.Prior S b) (hl : H.LowPrice S b) :
    Joint.LowBounds S E.board.Q P.site m E.board.Λ p δ b r.a := by
  obtain ⟨X,_,_⟩ := hl
  exact ⟨⟨X⟩,fun U => (H.sheet h U).mono (zero_le_one.trans h.bound)
    ((H.fit.price_sheet τ).trans (H.fit.third_le H.small))⟩

variable {f : SpinConfiguration N → ℝ} (hf : Walk.Tame ν.toMeasure f) (hf' : ∀ σ, |f σ| ≤ 1)
local notation "Y" => One.observe E.keep E.reg S E.two E.ne H.hY hf hf'

theorem mixed_price (h : H.Prior S b) (U : Mark R) :
    One.Charge P.site m J H.Λ (U.label s w) S.time (Y).mixed (fun _ => r.x * U.size^δ) := by
  have hK : K = Fintype.card ↥(slab s w R) * m := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr H.step).symm
  exact H.mixed Y (zero_le_one.trans E.high) ((by decide : 1 ≤ 10).trans E.first)
    H.fit.positive U hK (One.scaled_le E.two E.ne H.scale) H.rate h.shift

theorem fund (h : H.Prior S b) (hl : H.LowPrice S b) :
    One.Fund Y m J H.depth H.Λ p δ b C (r.low τ) (r.cubic τ) r.x := by
  obtain ⟨X,hX,hc⟩ := hl
  have ha : r.a * √τ ≤ r.moving τ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right H.fit.tiny.le) H.fit.pos.le
  have hv : E.board.Λ.v ≤ r.y/2 := by
    change r.y/4 ≤ r.y/2
    linarith [H.fit.positive]
  exact One.fund Y (A := A) rfl H.layout H.fit.positive H.fit.small hv H.count (phases E)
    (by linarith [H.moment]) h.bound H.fit.coefficient X H.fit.pos.le (H.fit.moving_pos τ)
    hc (One.charge_le (B := Y) X H.positive.le hX.le H.fit.pos.le ha) h.majorants
    H.fit.energy h.budget F.shift H.fit.paid H.fit.residual (H.fit.sheet_pos τ)
    (H.fit.price_cubic τ) (H.sheet h) (H.mixed_price hf hf' h)

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
