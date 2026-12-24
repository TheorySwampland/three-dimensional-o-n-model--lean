module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean over the signs of both colours of a function of the spins, as a
function of the environment, and its quadrant derivatives. The formula holds in
infinite volume and in every finite region with positive exterior signs,
continuity/plane-stiffness.md, (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope

open MeasureTheory
open Local (Reads Tables pairLaw star reads_score)
open Mark (Axes)
open Color (amplitude paint swirl swirlAt tint)
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {B : Finset Site} {v : Option (Finset Site)}
  {H : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}
  {η : SpinConfiguration N} {x : Site}

/-- Turning the environment turns the spin by the angle times both signs. -/
theorem paint_swirlAt (E : Axes N) (ω ζ : Site → Bool) (x : Site) (θ : ℝ)
    (η : SpinConfiguration N) : paint E ω ζ (swirlAt E x θ η) =
      swirlAt E x (sign (ω x) * sign (ζ x) * θ) (paint E ω ζ η) := by
  funext y
  by_cases h : y = x
  swap
  · simp only [paint, swirlAt, Function.update_of_ne h]
  subst h
  simp only [paint, swirlAt, Function.update_self]
  refine E.ext_spin ?_ ?_ ?_
  · rw [Color.base_tint]
    exact (E.base_join _ _ _).trans ((E.base_join _ _ _).trans (Color.base_tint _ _ _ _)).symm
  · rw [Color.p_tint, Local.p_swirl, Local.p_swirl, Color.p_tint, Color.q_tint]
    cases ω y <;> cases ζ y <;> simp [sign, Real.cos_neg, Real.sin_neg] <;> ring
  · rw [Color.q_tint, Local.q_swirl, Local.q_swirl, Color.p_tint, Color.q_tint]
    cases ω y <;> cases ζ y <;> simp [sign, Real.cos_neg, Real.sin_neg] <;> ring

/-- The mean over the signs, in a region or in infinite volume. -/
def boxMean (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ) (v : Option (Finset Site))
    (η : SpinConfiguration N) : ℝ := ∫ p, H (paint E p.1 p.2 η) ∂pairLaw β 0 E v η

/-- The covariance of the function with the score. -/
def boxCov (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∫ p, H (paint E p.1 p.2 η) * Local.score β 0 E v x η p ∂pairLaw β 0 E v η -
    (∫ p, H (paint E p.1 p.2 η) ∂pairLaw β 0 E v η) * ∫ p, Local.score β 0 E v x η p ∂pairLaw β 0 E v η

/-- The quadrant derivative of the mean over the signs. -/
def boxSlope (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∫ p, sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 η) ∂pairLaw β 0 E v η + boxCov β E H v x η

theorem reads_paint (hH : DependsOn H (B : Set Site)) (η : SpinConfiguration N) :
    Reads B fun p : Tables => H (paint E p.1 p.2 η) := fun p q h => hH fun x hx => by
  simp only [paint, (h x hx).1, (h x hx).2]

/-- The derivatives of a function read the same sites. -/
theorem dependsOn_deriv (hH : DependsOn H (B : Set Site)) (hB : ∀ x ∉ B, ∀ σ, D x σ = 0)
    (hd : ∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (D x σ) 0) (x : Site) :
    DependsOn (D x) (B : Set Site) := fun σ τ h => by
  by_cases hx : x ∈ B
  · have h1 : (fun θ => H (swirlAt E x θ σ)) = fun θ => H (swirlAt E x θ τ) := funext fun θ =>
      hH fun y hy => by
        by_cases hyx : y = x
        · subst hyx
          simp only [swirlAt, Function.update_self, h y hy]
        · simp only [swirlAt, Function.update_of_ne hyx, h y hy]
    have h2 := hd x σ
    rw [h1] at h2
    exact h2.unique (hd x τ)
  · rw [hB x hx, hB x hx]

theorem hasDerivAt_paint (hd : ∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (D x σ) 0)
    (x : Site) (η : SpinConfiguration N) (p : Tables) :
    HasDerivAt (fun θ => H (paint E p.1 p.2 (swirlAt E x θ η)))
      (sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 η)) 0 := by
  simp only [paint_swirlAt]
  let c := sign (p.1 x) * sign (p.2 x)
  have h1 : HasDerivAt (fun θ : ℝ => c * θ) c 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  have h2 : HasDerivAt (fun θ => H (swirlAt E x θ (paint E p.1 p.2 η)))
      (D x (paint E p.1 p.2 η)) (c * 0) := by
    rw [mul_zero]
    exact hd x _
  exact (h2.comp (0:ℝ) h1).congr_deriv (mul_comm _ _)

/-- The quadrant derivative of the mean, at an inner angle. -/
theorem hasDerivAt_boxMean (hβ : 0 ≤ β) (hH : DependsOn H (B : Set Site))
    (hd : ∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (D x σ) 0)
    (v : Option (Finset Site)) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ) (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) :
    HasDerivAt (fun θ => boxMean β E H v (swirlAt E x θ η)) (boxSlope β E H D v x η) 0 := by
  have h := Local.hasDerivAt_pair (s := 0) hβ v hp hq
    (F := fun θ p => H (paint E p.1 p.2 (swirlAt E x θ η))) (fun θ => reads_paint hH _)
    (hasDerivAt_paint hd x η)
  simp only [Local.swirlAt_zero] at h
  exact h

section Outside

theorem mem_neighborhood {Λ : Finset Site} {x y : Site} (hy : y ∈ Λ) (h : y ∈ adjacent x) :
    x ∈ neighborhood Λ := by
  obtain ⟨e, he⟩ := Directional.mem_adjacent_iff.mp h
  have hi : e ∈ incidentBonds Λ := mem_incident.mpr (by
    rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact .inr (h2 ▸ hy)
    · exact .inl (h1 ▸ hy))
  rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1 ▸ (endpoints_mem hi).1
  · exact h2 ▸ (endpoints_mem hi).2

/-- The score vanishes at the sites that share no bond with the region. -/
theorem score_out {Λ : Finset Site} (hx : x ∉ neighborhood Λ) (η : SpinConfiguration N) (p : Tables) :
    Local.score β 0 E (some Λ) x η p = 0 := by
  have h (a : Site → ℝ) (ω : Site → Bool) : Local.tension β 0 (some Λ) a x ω = 0 := by
    have h1 : ∑ y ∈ adjacent x, (if Local.Free (some Λ) x ∨ Local.Free (some Λ) y then
        a y * sign (ω y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ite_eq_right ?_
      rw [Local.free_some, Local.free_some, not_or]
      exact ⟨fun h => hx (subset_neighborhood Λ h), fun h => hx (mem_neighborhood h hy)⟩
    rw [Local.tension, h1, mul_zero, ite_self, add_zero, mul_zero]
  rw [Local.score, h, h, mul_zero, mul_zero, sub_self]

theorem boxSlope_out {Λ : Finset Site} (hB : ∀ x ∉ B, ∀ σ, D x σ = 0) (hx : x ∉ B)
    (hx' : x ∉ neighborhood Λ) (η : SpinConfiguration N) :
    boxSlope β E H D (some Λ) x η = 0 := by
  simp only [boxSlope, boxCov, hB x hx, score_out hx', mul_zero, integral_zero, sub_self, add_zero]

end Outside

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope
end
