module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cubic.Stack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Result

/-! The three low row decompositions at the scalar radius and their common cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {B : Column S ↥(slab s w R)}

open Joint (LowSplit)
open Joint.LowSplit (power rate fractionPower)
variable {d : ℕ} {A D E a c z η : ℝ}

/-- The packages required for a scalar drift, with a uniform price. -/
structure Control (B : Column S ↥(slab s w R)) (m J ℓ : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b c : ℝ) : Prop where
  layout : Layout Λ J ℓ δ
  moment : 1 ≤ p
  bound : 1 ≤ b
  nonneg : 0 ≤ c
  split : ∃ a, ∃ P : LowSplit S B.Q B.site m Λ p δ b a,
    (∀ U : Mark R, Nonempty (P.Package ℓ 1 U Bool c)) ∧
    (∀ U : Mark R, Nonempty (P.Package ℓ 2 U Bool c)) ∧
    (∀ U : Mark R, Nonempty (P.Package ℓ 3 U Unit c))

/-- Changing the radius preserves the actual low arrays and the masks. -/
def liftSplit {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
    (P : LowSplit S Q site m Λ p δ b a) (hu : 0 < u) :
    LowSplit S Q site m (atRadius Λ hu) p δ b a :=
  ⟨P.tame,P.pair,P.triple,P.step,P.start,P.g,P.δ₁,P.δ₂,P.l,P.N,P.family,
    P.known,P.gain,P.nonneg,P.small,P.ordered,P.label,P.monotone,P.phase,
    P.static,P.rest,P.moving⟩

theorem control (B : Column S ↥(slab s w R)) (P : LowSplit S B.Q B.site m Λ p δ b a)
    (hu : 0 < u) (hu' : u ≤ 1) (hr : Layout Λ J ℓ δ)
    (hK : K ≤ m^2) (hm : 0 < m) (hp : 1 ≤ p) (hb : 1 ≤ b)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (h : P.Charges z) (hcost : P.price z ≤ c) :
    Control B m J ℓ (atRadius Λ hu) p δ b c := by
  have hr' := layout_enlarge hr hu hu'
  have hb' := zero_le_one.trans hb
  have hcost' : 8*z ≤ c :=
    (le_add_of_nonneg_left (show 0 ≤ Lift.phasePrice P.l a by unfold Lift.phasePrice; positivity)).trans hcost
  have h' : (liftSplit P hu).Charges z := ⟨h.rest,h.moving,h.third⟩
  exact ⟨hr',hp,hb,(by positivity : 0 ≤ 8*z).trans hcost',a,liftSplit P hu,
    fun U => ⟨(h'.first hr' hK hm hp hb ha hz U).mono hb' hcost⟩,
    fun U => ⟨(h'.second hr' hK hm hp hb ha hz U).mono hb' hcost⟩,
    fun U => ⟨(h'.thirdPackage hr' hp hb hz U).mono hb' hcost'⟩⟩

theorem charge_le (P : LowSplit S B.Q B.site m Λ p δ b a)
    {τ : ℝ} (hτ : 0 ≤ τ) (hl : P.l ≤ 4*τ) (ha : 0 ≤ a) (hz : a * √τ ≤ z) :
    P.price z ≤ 40*z := by
  have h₁ : √P.l ≤ 2 * √τ := Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow,Real.sq_sqrt hτ]; linarith⟩
  unfold LowSplit.price Lift.phasePrice
  linarith [mul_le_mul_of_nonneg_right h₁ ha]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
