module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Twin

/-! Common constants for the first three single insertions and the two double insertions. -/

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

def direct (B : Column S ↥(slab s w R)) := B.linear 1 + B.linear 2 + B.linear 3
def squareTerm (B : Column S ↥(slab s w R)) :=
  (1/2:ℝ) • B.double 2 + (-1/2:ℝ) • B.double 3

theorem main_eq (B : Column S ↥(slab s w R)) : B.main = direct B + squareTerm B := by
  rw [Column.main,direct,squareTerm,add_assoc]

theorem direct_marked (hA : 1 ≤ A) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      ∀ {η : ℝ}, 0 ≤ η → Stack B m J Λ p δ b η B.raised →
      Charged B m J Λ p δ b (D * Lift.price Λ * c * η) (direct B) := by
  obtain ⟨D₁,h₁,f₁⟩ := linear_marked hA 1 (by decide)
  obtain ⟨D₂,h₂,f₂⟩ := linear_marked hA 2 (by decide)
  obtain ⟨D₃,h₃,f₃⟩ := linear_marked hA 3 (by decide)
  refine ⟨D₁+D₂+D₃,by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc η hη hg
  obtain ⟨a,P,hp₁,hp₂,hp₃⟩ := hc.split
  have h := ((f₁ hΛ hc hp₁ hη hg).add hc.moment (f₂ hΛ hc hp₂ hη hg)).add
    hc.moment (f₃ hΛ hc hp₃ hη hg)
  exact h.mono (zero_le_one.trans hc.bound) (le_of_eq (by ring))

theorem direct_plain (hA : 1 ≤ A) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      Charge B.site m J Λ none S.time (direct B)
        (fun ξ => D * Lift.price Λ * c * norm 4 (Lift.pulse B.site m J Λ none (B.raised ξ))) := by
  obtain ⟨D₁,h₁,f₁⟩ := linear_plain hA 1 (by decide)
  obtain ⟨D₂,h₂,f₂⟩ := linear_plain hA 2 (by decide)
  obtain ⟨D₃,h₃,f₃⟩ := linear_plain hA 3 (by decide)
  refine ⟨D₁+D₂+D₃,by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc
  obtain ⟨a,P,hp₁,hp₂,hp₃⟩ := hc.split
  have h := ((f₁ hΛ hc hp₁).add (f₂ hΛ hc hp₂)).add (f₃ hΛ hc hp₃)
  exact h.congr (fun _ _ _ => rfl) (fun _ => le_of_eq (by simp only [Pi.add_apply]; ring))

theorem double_cost (hA : 1 ≤ A) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      ∀ {C : ℝ}, 0 ≤ C → Masked B m J Λ p δ b C →
      Charged B m J Λ p δ b (D * Lift.price Λ * c^2 * C) (squareTerm B) := by
  obtain ⟨D₂,h₂,f₂⟩ := double_marked hA 2 (by decide) (by decide)
  obtain ⟨D₃,h₃,f₃⟩ := double_marked hA 3 (by decide) (by decide)
  refine ⟨D₂+D₃,by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc C hC hm
  obtain ⟨a,P,_,hp₂,hp₃⟩ := hc.split
  have h := ((f₂ hΛ hc hp₂ hC hm).shrink (by norm_num : |(1/2:ℝ)| ≤ 1)).add hc.moment
    ((f₃ hΛ hc hp₃ hC hm).shrink (by norm_num : |(-1/2:ℝ)| ≤ 1))
  exact h.mono (zero_le_one.trans hc.bound) (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
