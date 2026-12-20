module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Saturation

/-! For the aligned update the projection is unchanged and the
conditional square law is the aligned density of the finite comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

variable {F : (↥D → I) → ℝ}

theorem extend_inside (h : i ≠ j) (D : Finset Site) (U : Record i j) :
    extend (alignedExterior h U) (inside D U) = U := by
  funext x
  by_cases hx : x ∈ D <;> simp [extend,inside,hx,pr_alignedExterior]

theorem pr_unchanged (h : i ≠ j) (D : Finset Site) (U : Record i j) (z : ↥D → Circle) :
    pr i j (updateSample h (alignedExterior h U) (inside D U) z) = U := by
  funext x
  by_cases hx : x ∈ D <;>
    simp [pr,updateSample,fillRegion,Charge.joined,inside,alignedExterior,hx]

theorem integral_aligned_pr (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) {G : Record i j → ℝ} (hg : Continuous G) :
    (∫ τ, G (pr i j τ) ∂(alignedUpdate h β D μ).toMeasure) =
      ∫ τ, G (pr i j τ) ∂μ.toMeasure := by
  rw [integral_alignedUpdate h β D μ (F := fun τ => G (pr i j τ)) (hg.comp (continuous_pr i j))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  simp only [regenerate,circleIntegral,pr_unchanged,integral_const_mul]
  exact mul_div_cancel_right₀ _ (circleZ_pos _ _ _ _).ne'

theorem aligned_prediction (h : i ≠ j) (β : ℝ) (U : Record i j) (hf : Continuous F) :
    regenerate h β D U (alignedExterior h U) (fun τ => F (window D i τ)) =
      prediction β D F U := by
  let τ := alignedExterior h U
  let W := inside D U
  have ha (t : ↥D → I) (b c : Assignment D) :
      F (window D i (sample h τ W t b c)) = F (scaled U t) := by
    rw [window_sample h (Finset.Subset.refl D)]
    have he : extend τ W = U := extend_inside h D U
    rw [he]
    rfl
  have hn := integral_fixed h τ W β (F := fun ξ => F (window D i ξ))
    (hf.comp (continuous_window _ _)) (G := fun t => F (scaled U t)) ha
  have hd := integral_fixed h τ W β (F := fun _ => 1)
    continuous_const (G := fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul] at hd
  have he : extend τ W = U := extend_inside h D U
  have hi : coordinate i τ = length U := coordinate_aligned_first h U
  have hj : coordinate j τ = 0 := coordinate_aligned_second h U
  rw [he,hi,hj] at hn hd
  rw [regenerate,← mul_div_mul_left _ _ (signCount_pos (↥D)).ne']
  change signCount (↥D) * circleIntegral h β τ W (fun ξ => F (window D i ξ)) /
    (signCount (↥D) * circleZ h β τ W) = _
  rw [circleIntegral,circleZ,hn,hd,mul_div_mul_left _ _ (show fixed β D U ≠ 0 from
    (Real.exp_pos _).ne')]
  rfl

theorem integral_aligned_window (h : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (hf : Continuous F) :
    (∫ τ, F (window D i τ) ∂(alignedUpdate h β D μ).toMeasure) =
      ∫ τ, prediction β D F (pr i j τ) ∂μ.toMeasure := by
  rw [integral_alignedUpdate h β D μ (F := fun τ => F (window D i τ))
    (hf.comp (continuous_window _ _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => aligned_prediction h β _ hf)

theorem integral_aligned_square (h : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {x : Site} (hx : x ∈ D) :
    (∫ τ, (square i τ x).val ∂(alignedUpdate h β D μ).toMeasure) =
      ∫ τ, prediction β D (atSite D x) (pr i j τ) ∂μ.toMeasure := by
  simpa only [atSite_window hx] using integral_aligned_window h β μ (continuous_atSite D x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
