module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Control

/-! Adding the signed costs at a common mark and dropping a mark when only a deterministic bound is needed. -/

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

variable {F G : Stream K ↥(slab s w R)}

theorem Charge.shrink {t : ℝ} {x : Record K → ℝ} {I : Option (Set ↥(slab s w R))}
    (h : Charge B.site m J Λ I S.time F x) (ht : |t| ≤ 1) :
    Charge B.site m J Λ I S.time (t • F) x := by
  intro l ξ
  exact (h.scale t l ξ).trans (mul_le_of_le_one_left
    ((norm_nonneg _ _).trans (h l ξ)) ht)

namespace Charged

theorem mono (h : Charged B m J Λ p δ b C F) (hb : 0 ≤ b) (hC : C ≤ D) :
    Charged B m J Λ p δ b D F := by
  intro U
  obtain ⟨x,hx,he⟩ := h U
  exact ⟨x,hx.mono hb hC,he⟩

theorem plain (h : Charged B m J Λ p δ b C F) :
    Charge B.site m J Λ none S.time F (fun _ => C) := by
  obtain ⟨x,hx,he⟩ := h none
  refine he.congr (fun _ _ _ => rfl) fun ξ => ?_
  have h₀ : x ξ ≤ C * 1^(δ/2) := hx.weak ξ
  simpa only [Real.one_rpow,mul_one] using h₀

theorem add (h : Charged B m J Λ p δ b C F) (hp : 1 ≤ p)
    (h' : Charged B m J Λ p δ b D G) : Charged B m J Λ p δ b (C+D) (F+G) := by
  intro U
  obtain ⟨x,hx,he⟩ := h U
  obtain ⟨y,hy,hd⟩ := h' U
  exact ⟨_,hx.add hp hy,he.add hd⟩

theorem shrink (h : Charged B m J Λ p δ b C F) {t : ℝ} (ht : |t| ≤ 1) :
    Charged B m J Λ p δ b C (t • F) := by
  intro U
  obtain ⟨x,hx,he⟩ := h U
  exact ⟨x,hx,he.shrink ht⟩

theorem full (h : Charged B m J Λ p δ b C B.main)
    (h' : Charged B m J Λ p δ b D B.pure)
    (h'' : Charged B m J Λ p δ b E B.mixed) (hp : 1 ≤ p) :
    Charged B m J Λ p δ b (C+D+E) B.full := by
  intro U
  obtain ⟨x,hx,he⟩ := h U
  obtain ⟨y,hy,hd⟩ := h' U
  obtain ⟨z,hz,hg⟩ := h'' U
  exact ⟨_,(hx.add hp hy).add hp hz,B.full_charge he hd hg⟩

end Charged

theorem Stack.plain (h : Stack B m J Λ p δ b C F) (ξ : Record K) :
    norm 4 (Lift.pulse B.site m J Λ none (F ξ)) ≤ C := by
  have h₀ : norm 4 (Lift.pulse B.site m J Λ none (F ξ)) ≤ C * 1^(δ/2) := (h none).weak ξ
  simpa only [Real.one_rpow,mul_one] using h₀

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
