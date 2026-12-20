module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.LocalError

/-! Identify both finite sign probabilities in the amplitude estimate
with the one-axis kernels on the original spin space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Sign (Assignment height)
open Replacement (assign assign_in assign_out signAt plusMag height_abs height_flip)
open scoped InnerProductSpace

variable {N : ℕ+} {D Λ : Finset Site} {β : ℝ} {u : Spin N} {τ : SpinConfiguration N}
  {z : Site → ℝ}

theorem value_in (hi : ∀ x ∈ Λ, z x = |height u (τ x)|) (b : Assignment Λ)
    {x : Site} (hx : x ∈ Λ) : value z b x = height u (assign u τ b x) := by
  rw [value,hi x hx,signAt,dite_eq_left hx,assign_in _ _ _ hx,height_flip,height_abs,mul_comm]

theorem value_eq (hi : ∀ x ∈ Λ, z x = |height u (τ x)|)
    (ho : ∀ x ∉ Λ, z x = height u (τ x)) (b : Assignment Λ) (x : Site) :
    value z b x = height u (assign u τ b x) := by
  by_cases hx : x ∈ Λ
  · exact value_in hi b hx
  · rw [value,ho x hx,signAt,dite_eq_right hx,mul_one,assign_out _ _ _ hx]

theorem prob_eq_chance (hi : ∀ x ∈ Λ, z x = |height u (τ x)|)
    (ho : ∀ x ∉ Λ, z x = height u (τ x)) (β : ℝ) (b : Assignment Λ) :
    prob β z b = Replacement.chance u β τ b := by
  rw [prob,Replacement.chance,div_eq_div_iff (mass_pos _ _ _).ne'
    (Replacement.mass_pos _ _ _ _).ne',mass,Replacement.mass,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w,energy,Replacement.factor_energy,Pressure.energy_apply,← Real.exp_add,← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg (fun t => Real.exp (β*t)) (Finset.sum_congr rfl ?_)
  intro e _
  simp only [Replacement.bond_assign,value_eq hi ho]
  ring

theorem prob_eq_freeChance (hi : ∀ x ∈ Λ, z x = |height u (τ x)|)
    (ho : ∀ x ∉ Λ, z x = 0) (β : ℝ) (b : Assignment Λ) :
    prob β z b = Replacement.freeChance u β τ b := by
  rw [prob,Replacement.freeChance,div_eq_div_iff (mass_pos _ _ _).ne'
    (Replacement.freeMass_pos _ _ _ _).ne',mass,Replacement.freeMass,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w,energy,Replacement.freeFactor_energy,← Real.exp_add,← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg (fun t => Real.exp (β*t)) (Finset.sum_congr rfl ?_)
  intro e _
  by_cases hx : e.1 ∈ Λ
  · by_cases hy : target e ∈ Λ
    · simp only [Replacement.freeBond,hx,hy,and_self,ite_true,Replacement.bond_assign,
        value_in hi _ hx,value_in hi _ hy]
      ring
    · simp [Replacement.freeBond,hy,value,ho _ hy]
  · simp [Replacement.freeBond,hx,value,ho _ hx]

theorem signComparison_of_height (hβ : 0 ≤ β) (h : neighborhood D ⊆ Λ)
    {ρ c : Site → ℝ} {a : ↥Λ → I}
    (hi : ∀ x ∈ Λ, profile ρ c a x = |height u (τ x)|)
    (ho : ∀ x ∉ Λ, c x = height u (τ x)) :
    SignComparison β D Λ (profile ρ c a) (profile ρ 0 a)
      (∑ x ∈ neighborhood D, plusMag u β Λ τ x) := by
  have hi' (x : Site) (hx : x ∈ Λ) : profile ρ 0 a x = |height u (τ x)| := by
    rw [← hi x hx,profile_in _ _ _ hx,profile_in _ _ _ hx]
  intro f hf hb
  simp only [prob_eq_chance hi (fun x hx => (profile_out ρ c a hx).trans (ho x hx)),
    prob_eq_freeChance hi' (fun _ hx => profile_out ρ 0 a hx)]
  exact Replacement.abs_sign_sub_free hβ u τ h f hf hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
