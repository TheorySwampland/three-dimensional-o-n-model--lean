module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Residual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Tiny

/-! The common estimates for both the scalar test and any bounded response column. -/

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

variable {x y τ : ℝ}

/-- `c` pays the low decompositions, `z` the cubic noise, and `x` each negligible error. -/
structure Fund (B : Column S ↥(slab s w R)) (m J ℓ : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b C c z x : ℝ) : Prop where
  rows : Control B m J ℓ Λ p δ b c
  prior : Masked B m J Λ p δ b (2*C)
  cubic : Stack B m J Λ p δ b z B.cubic
  low : Stack B m J Λ p δ b (2*(x+z)) B.low
  pure : Charged B m J Λ p δ b x B.pure
  mixed : Charged B m J Λ p δ b x B.mixed

theorem fund (B : Column S ↥(slab s w R)) (hΛ : Λ.A = A) (hr : Layout Λ J ℓ δ)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : Λ.v ≤ u/2)
    (hK : K ≤ m^2) (hm : 0 < m) (hp : 1 ≤ p) (hb : 1 ≤ b) (hC : 1 ≤ C)
    (P : LowSplit S B.Q B.site m Λ p δ b a)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hc : P.Charges y) (hcost : P.price y ≤ c)
    (hM : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (hE : 0 ≤ E) (he : B.Budget E) (hf : Residual A C D)
    (hx : D * Lift.price (atRadius Λ hu) * E ≤ x) (hx' : x ≤ 1/10000)
    (hη : 0 ≤ η) (hz : 16 * (u^3)⁻¹ * C * η ≤ z)
    (ht : ∀ U : Mark R, Joint.One S.chance.tree p δ b η U (fun ξ =>
      norm 2 (Lift.sheet B.site m (U.label s w) (S.reported B.Q 3 ξ))))
    (hmix : ∀ U : Mark R, Charge B.site m J (atRadius Λ hu) (U.label s w) S.time B.mixed
      (fun _ => x * U.size^δ)) :
    Fund B m J ℓ (atRadius Λ hu) p δ b C c z x := by
  have hp' := zero_lt_one.trans_le hp
  have hb' := zero_le_one.trans hb
  obtain ⟨h₁,h₂⟩ := hf.pay hΛ hr hu hu' (by linarith) hp hb hM hE he (hx.trans hx')
  have h₃ := (Cubic.stack hu hv hp (zero_le_one.trans hC) hη hM ht).mono hb' hz
  have hx₀ := (mul_nonneg (mul_nonneg hf.positive.le (Lift.price_pos _).le) hE).trans hx
  refine ⟨control B P hu hu' hr hK hm hp hb ha hy hc hcost,masked_of_pair hu hv hp' hM,
    h₃,?_,h₂.mono hb' hx,fun U => ?_⟩
  · exact ((h₁.mono hb' hx).add (h₃.neg hp'.le) hp).bound hp' zero_le_two B.low_le
  · have hi := U.size_pos
    exact ⟨_,Joint.One.of_const hp' hb hx₀ hr.positive.le (fun _ => by positivity)
      (fun _ => le_rfl),hmix U⟩

namespace Fund

variable (h : Fund B m J ℓ Λ p δ b C c z x)
include h

theorem low_plain (ξ : Record K) :
    B.lowPart (weight B.site m J Λ none) ξ ≤ (2*(x+z))^2 := by
  rw [← B.low_sq]
  exact pow_le_pow_left₀ (norm_nonneg _ _) (h.low.plain ξ) 2

theorem raised_plain (ξ : Record K) :
    norm 4 (Lift.pulse B.site m J Λ none (B.raised ξ)) ≤
      2 * B.pulse (weight B.site m J Λ none) ξ + z := by
  rw [B.raised_eq,Pi.add_apply,pulse_add,← B.observed_norm]
  exact (Schatten.norm_add_le (by norm_num) _ _).trans
    (add_le_add (pulse_bound zero_le_two _ _ (Four.raw_le B ξ)) (h.cubic.plain ξ))

end Fund

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
