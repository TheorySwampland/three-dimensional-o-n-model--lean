module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.Ring

/-! The conditional magnetization at the center of a finite cube
can replace its spin in a weighted correlation with an exterior site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Prediction (siteTest site_local gap_le gap_self)
open Equator.Window.Ramp.Budget.Trial.Relay (Covariant)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)

local notation "Ω" => SpinConfiguration 2

/-- The actual finite-volume magnetization with the row exterior held fixed. -/
def q (b : Length.Band) (k : ℕ) (σ : Ω) : SpinSpace 2 :=
  magnetization (updateLaw b (move 0 (box k)) σ)

theorem q_apply (b : Length.Band) (k : ℕ) (σ : Ω) (i : Fin 2) :
    q b k σ i = ∫ τ, (τ 0).val i ∂(updateLaw b (move 0 (box k)) σ).toMeasure :=
  magnetization_apply _ _

theorem q_continuous (b : Length.Band) (k : ℕ) : Continuous (q b k) :=
  (continuous_magnetization 2).comp (continuous_updateLaw 2 b (move 0 (box k)))

theorem q_covariant (b : Length.Band) (k : ℕ) : Covariant (q b k) := by
  intro U σ
  unfold q
  rw [← rotate_updateLaw U b (move 0 (box k)) σ, magnetization_rotate]

theorem q_depends (b : Length.Band) (k : ℕ) :
    DependsOn (q b k) (neighborhood (move 0 (box k)) : Set Site) := by
  intro σ τ he
  ext i
  rw [q_apply b k σ i,q_apply b k τ i]
  change (∫ ω, siteTest 0 i ω ∂(updateLaw b (move 0 (box k)) σ).toMeasure) =
    ∫ ω, siteTest 0 i ω ∂(updateLaw b (move 0 (box k)) τ).toMeasure
  rw [integral_updateLaw,integral_updateLaw]
  exact site_local b (gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))) i he

theorem q_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (k : ℕ), 1 ≤ k → (8 : ℝ)*k*m b ≤ 1 →
      ∀ σ i, |q b k σ i| ≤ K * leg (XY.freeState b) k := by
  obtain ⟨K,hK,h⟩ := spin_bound
  refine ⟨K,hK,?_⟩
  intro b k hk hm σ i
  rw [q_apply b k σ i]
  exact h b 0 k hk hm σ i

theorem pinned_inside {b : Length.Band} {k : ℕ} {A : Finset Site} {W : Ω → ℝ}
    {C K : ℝ} (hA : neighborhood (move 0 (box k)) ⊆ A) (hW : Continuous W)
    (hInv : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, W (rotateConfig U σ) = W σ)
    (hdep : DependsOn W (A : Set Site)) (hC : 0 ≤ C)
    (hW₂ : (∫ σ, (W σ)^2 ∂(XY.freeState b).toMeasure) ≤ C^2)
    (hq : ∀ σ, |q b k σ 0| ≤ K * leg (XY.freeState b) k) :
    Inside b A (fun σ => W σ • q b k σ) 0 (C * K * leg (XY.freeState b) k) := by
  let R := K * leg (XY.freeState b) k
  have hR : 0 ≤ R := (abs_nonneg _).trans (hq XY.aligned)
  refine ⟨hW.smul (q_continuous b k),?_,?_,?_,?_⟩
  · intro U σ
    change W (rotateConfig U σ) • q b k (rotateConfig U σ) = U (W σ • q b k σ)
    rw [hInv U σ,q_covariant b k U σ,map_smul]
  · intro σ τ he
    change (W σ • q b k σ) 0 = (W τ • q b k τ) 0
    rw [hdep he,q_depends b k (fun x hx => he x (hA hx))]
  · simpa only [R,mul_assoc] using mul_nonneg hC hR
  have hcoord : Continuous (fun σ => q b k σ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (q_continuous b k)
  have hi := (hW.pow 2).integrable_of_hasCompactSupport
    (μ := (XY.freeState b).toMeasure) (.of_compactSpace _)
  change (∫ σ, (W σ * q b k σ 0)^2 ∂(XY.freeState b).toMeasure) ≤ _
  calc
    _ ≤ ∫ σ, R^2 * (W σ)^2 ∂(XY.freeState b).toMeasure := by
      refine integral_mono (((hW.mul hcoord).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (hi.const_mul _) fun σ => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (hq σ) 2
      rw [sq_abs] at he
      rw [mul_pow,mul_comm (R^2)]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = R^2 * (∫ σ, (W σ)^2 ∂(XY.freeState b).toMeasure) := integral_const_mul _ _
    _ ≤ R^2 * C^2 := mul_le_mul_of_nonneg_left hW₂ (sq_nonneg _)
    _ = _ := by dsimp [R]; ring

theorem pinned_mixed (b : Length.Band) (k : ℕ) {W : Ω → ℝ} {y : Site}
    (hy : y ∉ move 0 (box k)) (hW : Continuous W)
    (hWext : DependsOn W ((move 0 (box k) : Set Site)ᶜ)) :
    mixed b (fun σ => W σ • q b k σ) 0 y =
      ∫ σ, W σ * (σ 0).val 0 * (σ y).val 0 ∂(XY.freeState b).toMeasure := by
  let U := move 0 (box k)
  let F (σ : Ω) := (σ 0).val 0
  let H (σ : Ω) := W σ * (σ y).val 0
  have hfix (σ : Ω) (η : Pattern 2 U) : H (fillRegion U σ η) = H σ := by
    have he : W (fillRegion U σ η) = W σ :=
      hWext fun x hx => by simp [fillRegion,show x ∉ U from hx]
    have hy' : fillRegion U σ η y = σ y := by simp [fillRegion,show y ∉ U from hy]
    unfold H
    rw [he,hy']
  have h := integral_update_mul (F := F) (G := H) (XY.freeState_gibbs b) U
    (siteTest 0 0).continuous (hW.mul (siteTest y 0).continuous) hfix
  calc
    mixed b (fun σ => W σ • q b k σ) 0 y =
        ∫ σ, (∫ τ, F τ ∂(updateLaw b U σ).toMeasure) * H σ
          ∂(XY.freeState b).toMeasure := by
      unfold mixed
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change (W σ * q b k σ 0) * (σ y).val 0 = _
      calc
        _ = q b k σ 0 * H σ := by dsimp only [H]; ring
        _ = _ := congrArg (fun t : ℝ => t * H σ) (q_apply b k σ 0)
    _ = ∫ σ, F σ * H σ ∂(XY.freeState b).toMeasure := h.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun σ => by dsimp only [F,H]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
