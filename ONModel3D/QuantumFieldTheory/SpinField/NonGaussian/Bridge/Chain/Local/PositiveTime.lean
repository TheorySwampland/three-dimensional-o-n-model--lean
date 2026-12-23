module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Double

/-! Paths with three marks are bounded by the third moments of the times in the windows. A window without time in the mean therefore has no common time with a separated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Marks (powerTime dose ensemble)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ b : Point 2 → ℝ}

/-- Paths with three marks are bounded by the third moments of the times. -/
theorem arms_time (hν : IsFreeBoundaryState betaChi ν) (hπ : Spread r π) (hφ : Spread r φ) (hχ : Spread r χ)
    (hb : Leg t b) (Λ : Finset Site) (n : ℕ) :
    armsSum Λ ν n π b φ χ b ≤ powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) (inside Λ (mark ν n π)) 1 3 +
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) (inside Λ (mark ν n φ)) 1 3 +
        powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) (inside Λ (mark ν n χ)) 1 3 := by
  obtain ⟨M,L,hB⟩ := hb.bump
  have hU := markUnit_pos hν n
  have h₀ {ψ : Point 2 → ℝ} (hψ : Spread r ψ) : 0 ≤ inside Λ (mark ν n ψ) := fun x => div_nonneg (hψ.nonneg _) hU.le
  have h₁ : 0 ≤ inside Λ (leg ν n b) := fun x => leg_nonneg hν hB x.val
  refine (arms_spend (h₀ hπ) (h₀ hφ) h₁ (h₀ hχ)).trans ?_
  have hi (f : (↥Λ → ℝ) → ℝ) (hf : Continuous f) := Marks.ensemble_integrable (freeGraph betaChi_pos.le Λ) h₁ 1 hf
  have hc (ψ : ↥Λ → ℝ) := Marks.dose_cont ψ 1
  have i (ψ : Point 2 → ℝ) : Integrable (fun ρ => dose (inside Λ (mark ν n ψ)) 1 ρ^3) (ensemble (freeGraph betaChi_pos.le Λ)
    (inside Λ (leg ν n b)) 1) := hi _ ((hc _).pow 3)
  have i₂ : Integrable (fun ρ => dose (inside Λ (mark ν n π)) 1 ρ^3+dose (inside Λ (mark ν n φ)) 1 ρ^3)
    (ensemble (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) 1) := (i π).add (i φ)
  rw [powerTime,powerTime,powerTime,← integral_add (i π) (i φ),← integral_add i₂ (i χ)]
  refine integral_mono_ae (hi _ ((hc _).mul ((hc _).mul (hc _)))) (i₂.add (i χ))
    ((Marks.ensemble_bound (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) 1).mono fun ρ hρ => ?_)
  have d₁ := Marks.dose_nonneg (h₀ hπ) hρ.2
  have d₂ := Marks.dose_nonneg (h₀ hφ) hρ.2
  have d₃ := Marks.dose_nonneg (h₀ hχ) hρ.2
  change dose (inside Λ (mark ν n π)) 1 ρ*(dose (inside Λ (mark ν n φ)) 1 ρ*dose (inside Λ (mark ν n χ)) 1 ρ) ≤
    dose (inside Λ (mark ν n π)) 1 ρ^3+dose (inside Λ (mark ν n φ)) 1 ρ^3+dose (inside Λ (mark ν n χ)) 1 ρ^3
  generalize dose (inside Λ (mark ν n π)) 1 ρ = A at d₁ ⊢
  generalize dose (inside Λ (mark ν n φ)) 1 ρ = B at d₂ ⊢
  generalize dose (inside Λ (mark ν n χ)) 1 ρ = C at d₃ ⊢
  have k := mul_nonneg (add_nonneg (add_nonneg d₁ d₂) d₃) (add_nonneg (add_nonneg (sq_nonneg (A-B)) (sq_nonneg (B-C))) (sq_nonneg (C-A)))
  have k₁ : (A+B+C)*((A-B)^2+(B-C)^2+(C-A)^2) = 2*(A^3+B^3+C^3)-6*(A*(B*C)) := by ring
  rw [k₁] at k
  have k₂ : 0 ≤ A^3+B^3+C^3 := by positivity
  linarith only [k,k₂]

variable (W : World ν η U v)
include W

/-- A window without time in the mean has no common time with any separated window. -/
theorem cross_vanish (hπ : Spread r π) (h₀ : π ≠ 0) (hφ : Spread r φ) (hf : Far δ π φ) (hb : Leg t b) (hr : r < t)
    (hδ : 0 < δ) (hz : ∫ X, π X*(legsValue ν U v b b X/2) = 0) :
    ∫ X, π X*((∫ y, φ y*crossValue ν U v b b X y)/4) ≤ 0 := by
  have hν := W.joint.free
  have C := cast hπ h₀ hφ hφ hb hb hf hf hr hδ
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  obtain ⟨C₁,hC₁,h₁⟩ := time_bound W hb.bump hπ.bump 3
  obtain ⟨C₂,hC₂,h₂⟩ := time_bound W hb.bump hφ.bump 3
  obtain ⟨Ω₁,g₁⟩ := one_box W.joint.grows h₁
  obtain ⟨Ω₂,g₂⟩ := one_box W.joint.grows h₂
  let Λ : ι → Finset Site := fun i => Λ₀ i ∪ (Ω₁ i ∪ Ω₂ i)
  obtain ⟨H⟩ := hΛ Λ (.of_forall fun i => Finset.subset_union_left)
  have l₁ : Tendsto (fun i : H.S => plainSum (Λ i) ν (v i) π b b) H.g (𝓝 0) := by
    have := H.plain W C 0
    change Tendsto _ _ (𝓝 (∫ X, π X*(legsValue ν U v b b X/2))) at this
    rwa [hz] at this
  have l₂ : Tendsto (fun i : H.S => crossSum (Λ i) ν (v i) π b φ b) H.g
      (𝓝 (∫ X, π X*((∫ y, φ y*crossValue ν U v b b X y)/4))) := H.crossed W C 0 0 0
  set X₀ := ∫ X, π X*((∫ y, φ y*crossValue ν U v b b X y)/4)
  have key (c : ℝ) : 0 ≤ c^2*0-4*c*X₀+(6*C₁+12*C₂) := by
    refine ge_of_tendsto (((l₁.const_mul (c^2)).sub (l₂.const_mul (4*c))).add_const _) ?_
    filter_upwards [H.along.eventually g₁,H.along.eventually g₂] with i k₁ k₂
    have k₃ := k₁ (Λ i) (Finset.subset_union_left.trans Finset.subset_union_right)
    have k₄ := k₂ (Λ i) (Finset.subset_union_right.trans Finset.subset_union_right)
    have k₅ := H.square hπ.nonneg i 0 0 c
    change 0 ≤ c^2*plainSum (Λ i) ν (v i) π b b-4*c*crossSum (Λ i) ν (v i) π b φ b +
      2*armsSum (Λ i) ν (v i) π b φ φ b+4*tailSum (Λ i) ν (v i) π b φ φ b at k₅
    rw [tail_eq] at k₅
    have k₆ := arms_time hν hπ hφ hφ hb (Λ i) (v i)
    have k₇ := arms_time hν hφ hπ hφ hb (Λ i) (v i)
    linarith only [k₃,k₄,k₅,k₆,k₇]
  by_contra! hn
  have k := key ((6*C₁+12*C₂+1)/(4*X₀))
  have e : 4*((6*C₁+12*C₂+1)/(4*X₀))*X₀ = 6*C₁+12*C₂+1 := by field_simp
  rw [e] at k
  linarith only [k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
