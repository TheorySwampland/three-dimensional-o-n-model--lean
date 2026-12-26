module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Rest

/-! A single scalar dominates both the whole stoppage and all the predictable
divisions. The constants do not depend on the volume, radius or the common label.
See positive/insert.md (8), (9). -/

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

theorem refined_count (M : ℕ) (hm : 0 < M) :
    ((Cut.count M * (M+1) : ℕ) : ℝ) ≤ 10 * (M:ℝ)^3 := by
  rw [Nat.cast_mul (Cut.count M),Nat.cast_add M 1,Nat.cast_one]
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hm
  refine (mul_le_mul (Cut.count_le hm) (show (M:ℝ)+1 ≤ 2*M by linarith)
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem DriftBound.mono {act : ℕ → Record K → Prop} {ζ C₀ : ℝ}
    (h : DriftBound S Q site m J Λ act p δ B c ζ C₀) (hB : 0 ≤ B)
    (hc : c ≤ c') : DriftBound S Q site m J Λ act p δ B c' ζ C₀ := by
  intro F hF I I'
  obtain ⟨f,hf,h₁,h₂⟩ := h F hF I I'
  exact ⟨f,hf.mono hB hc,h₁,h₂⟩

theorem charged_divide :
    ∃ C₀ l : ℝ, 0 < C₀ ∧ 0 < l ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B a D c : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {act : ℕ → Record K → Prop}, 0 < p → 0 < D →
      (∀ j < K, ∀ ξ, j < S.time ξ ↔ live act j ξ) →
      (∀ I I' : Mark R, Charged P J I I' 208 D c (rest S Q)) →
      DriftBound S Q site m J Λ act p δ B (l*D*c) (1/10^10) C₀ := by
  obtain ⟨C₀,l,hC₀,hl,h⟩ := Cut.divided_of_paid 208 3 (by norm_num : (1:ℝ) ≤ 10)
    (by norm_num : (0:ℝ) < 1/10^7) (by norm_num)
    (by norm_num [fractionPower] : 0 ≤ fractionPower) (by norm_num [fractionPower])
    (by norm_num [rate] : 0 ≤ rate) (ζ := 1/10^10) (by norm_num [fractionPower,rate])
  refine ⟨C₀,1+l,hC₀,by positivity,fun {Ω} _ {μ K m J R T S s w Q site Λ p δ B a D c P act}
    hp hD hact ho F hF I I' => ?_⟩
  obtain ⟨f,hf,h₁⟩ := ho I I'
  obtain ⟨h₂,h₃⟩ := h (fixed := P.clock) hD refined_count
    (Cut.refined_fibered (Cut.divide_fibered P.ordered) K) S.le hact h₁
    (D := driftBlock site m J Λ I I' F) (fun j ξ hj => by rw [driftBlock,hF j ξ hj]; rfl)
  refine ⟨_,hf.scale hp (by positivity : 0 ≤ (1+l)*D),fun ξ => (h₂ ξ).mono ?_,
    h₃.mono (fun ξ => mul_nonneg hl.le (mul_nonneg hD.le (hf.nonneg ξ))) fun ξ => ?_⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hD.le (hf.nonneg ξ)) (by linarith)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hD.le (hf.nonneg ξ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
