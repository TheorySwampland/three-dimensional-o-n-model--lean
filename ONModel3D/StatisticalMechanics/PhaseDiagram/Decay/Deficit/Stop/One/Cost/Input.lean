module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Linear

/-! A common price for the old rows, also after arbitrary deterministic grade weights. -/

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

/-- Both inputs for a double insertion, uniformly over the signed segment sums. -/
def Masked (B : Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b C : ℝ) : Prop :=
  ∃ x : Mark R → Record K → ℝ,
    (∀ U, Joint.One S.chance.tree p δ b C U (x U)) ∧
    ∀ U : Mark R, ∀ ξ, ∀ z : Mask K, Lift.Cover
      (fun k : Fin K => Lift.cellRows B.site m J Λ (U.label s w) k (z.act B.input ξ k)) (x U ξ)

theorem masked_of_pair (hu : 0 < u) (hv : Λ.v ≤ u/2) (hp : 0 < p)
    (hM : Joint.Majorants S B.Q B.site m J Λ p δ b C) :
    Masked B m J (atRadius Λ hu) p δ b (2*C) :=
  masked B hu ((div_le_iff₀ hu).mpr (by linarith)) hM hp

theorem Masked.bands (h : Masked B m J Λ p δ b C) (hr : Layout Λ J ℓ δ) (ξ : Record K)
    (k : Fin K) :
    Lift.Bands Λ ℓ (fun I => Lift.cellRows B.site m J Λ I k (B.input ξ k))
      (2 * 4^(δ/2) * C) power := by
  obtain ⟨x,hx,hz⟩ := h
  have he : power ≤ Λ.A/2 * (δ/2) := by
    linarith [hr.moving,show 0 ≤ power by unfold LowSplit.power; positivity]
  refine (Lift.marked_cellRows _ _ _ _ _ _).of_marks hr.rank hr.height hr.coord
    (div_nonneg hr.positive.le zero_le_two) he fun U => ?_
  let z : Mask K := ⟨fun _ _ => 1,by simp⟩
  have h₁ := (hz U ξ z).norm_le k
  have hz' : z.act B.input ξ k = B.input ξ k := by funext a i; simp [Mask.act,z]
  rw [hz'] at h₁
  exact h₁.trans ((hx U).weak ξ)

theorem Masked.unmarked (h : Masked B m J Λ p δ b C) (hr : Layout Λ J ℓ δ) (ξ : Record K)
    (z : Mask K) : Lift.Cover
      (fun k : Fin K => Lift.cellRows B.site m J Λ none k (z.act B.input ξ k))
      (2 * 4^(δ/2) * C) := by
  obtain ⟨x,hx,hz⟩ := h
  have h₁ : x none ξ ≤ C * 1^(δ/2) := (hx none).weak ξ
  rw [Real.one_rpow,mul_one] at h₁
  have h₂ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4)
    (div_nonneg hr.positive.le zero_le_two)
  exact (hz none ξ z).mono (h₁.trans (le_mul_of_one_le_left
    (((hx none).nonneg ξ).trans h₁) (by linarith)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
