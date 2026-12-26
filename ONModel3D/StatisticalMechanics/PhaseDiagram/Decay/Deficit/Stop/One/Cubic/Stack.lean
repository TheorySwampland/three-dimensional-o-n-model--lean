module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cubic.Pulse

/-! Price of the cubic correction at the larger radius. Each strong mark occurs just once. -/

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

variable {z : ℝ}

theorem Cubic.stack (hu : 0 < u) (hv : Λ.v ≤ u/2) (hp : 1 ≤ p) (hC : 0 ≤ C) (hz : 0 ≤ z)
    (h : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (ht : ∀ U : Mark R, Joint.One S.chance.tree p δ b z U (fun ξ =>
      norm 2 (Lift.sheet B.site m (U.label s w) (S.reported B.Q 3 ξ)))) :
    Stack B m J (atRadius Λ hu) p δ b (16 * (u^3)⁻¹ * C * z) B.cubic := by
  choose D hD hl ha using h
  let a (U : Mark R) (ξ : Record K) := √(norm 4 (D U ξ))
  have h₁ (U : Mark R) (ξ : Record K) : Lift.Cover (B.current m J Λ (U.label s w) ξ) (a U ξ) :=
    B.covered _ ξ (hD U ξ) (hl U ξ)
  have h₂ : 0 < p := by linarith
  intro U
  have h₃ := (((ha U).scale h₂ hz).add hp ((ht U).scale h₂ hC)).scale h₂
    (by positivity : 0 ≤ 8 * (u^3)⁻¹)
  rw [show 16 * (u^3)⁻¹ * C * z = 8 * (u^3)⁻¹ * (z*C + C*z) by ring]
  refine h₃.le h₂.le (fun _ => norm_nonneg _ _) fun ξ => ?_
  have h₄ : norm 2 (Lift.sheet B.site m none (S.reported B.Q 3 ξ)) ≤ z * (1:ℝ)^(δ/2) :=
    (ht none).weak ξ
  rw [Real.one_rpow,mul_one] at h₄
  have h₅ : a none ξ ≤ C * (1:ℝ)^(δ/2) := (ha none).weak ξ
  rw [Real.one_rpow,mul_one] at h₅
  refine (Cubic.pulse hu hv (fun j => B.adds_cubic j ξ) (h₁ U ξ).nonneg (h₁ none ξ).nonneg
    (h₁ U ξ).norm_le (h₁ none ξ).norm_le).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h₄ (h₁ U ξ).nonneg) ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left h₅ (norm_nonneg _ _)).trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
