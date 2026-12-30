module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Pinned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import Mathlib.Tactic.Ring

/-! A product of spins at separated outer sites reads a local observable with
the size of its first absolute moment. Each outer spin is replaced by its
conditional mean in a ball, which has the size of one magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open LayerBridge.Exterior
open Stress.Fixed
open Equator.Window.Prediction (siteTest)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)

local notation "Ω" => SpinConfiguration 2

/-- The conditional mean of one spin component in the ball around its site. -/
def centerMean (b : Length.Band) (d : ℕ) (y : Site) (i : Fin 2) (σ : Ω) : ℝ :=
  Contact.project b (move y (box d)) (fun τ => (τ y).val i) σ

theorem centerMean_continuous (b : Length.Band) (d : ℕ) (y : Site) (i : Fin 2) :
    Continuous (centerMean b d y i) :=
  Contact.project_continuous b _ (siteTest y i).continuous

private theorem self_mem (d : ℕ) (y : Site) : y ∈ move y (box d) := by
  have h := (mem_move (Λ := box d) y 0).mpr (Critical.mem_box_norm.mpr (by simp))
  rwa [add_zero] at h

theorem centerMean_depends (b : Length.Band) (d : ℕ) (y : Site) (i : Fin 2) :
    DependsOn (centerMean b d y i) (neighborhood (move y (box d)) : Set Site) := by
  refine Contact.project_depends b _ (siteTest y i).continuous fun σ τ h => ?_
  exact congrArg (fun s : Spin 2 => s.val i) (h y (self_mem d y))

variable {n : ℕ} {A : Finset Site} {W : Ω → ℝ}

theorem word_continuous (l : Fin n → Fin 2) (w : Fin n → Site) :
    Continuous fun σ : Ω => ∏ k, (σ (w k)).val (l k) :=
  continuous_finsetProd _ fun k _ => (siteTest (w k) (l k)).continuous

private theorem step (b : Length.Band) (d : ℕ) (hW : Continuous W)
    (hA : DependsOn W (A : Set Site)) (l : Fin (n+1) → Fin 2) (w : Fin (n+1) → Site)
    (hd : Disjoint (move (w 0) (box d)) A)
    (hs : ∀ k : Fin n, w k.succ ∉ move (w 0) (box d)) :
    (∫ σ, W σ * ∏ k, (σ (w k)).val (l k) ∂(XY.freeState b).toMeasure) =
      ∫ σ, (W σ * centerMean b d (w 0) (l 0) σ) * ∏ k : Fin n, (σ (w k.succ)).val (l k.succ)
        ∂(XY.freeState b).toMeasure := by
  let U := move (w 0) (box d)
  let H (σ : Ω) := W σ * ∏ k : Fin n, (σ (w k.succ)).val (l k.succ)
  have hfix (σ : Ω) (η : Pattern 2 U) : H (fillRegion U σ η) = H σ := by
    have he : W (fillRegion U σ η) = W σ := hA fun x hx => by
      have : x ∉ U := Finset.disjoint_right.mp hd (Finset.mem_coe.mp hx)
      simp [fillRegion,this]
    unfold H
    rw [he]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    have : w k.succ ∉ U := hs k
    simp [fillRegion,this]
  have h := (Detect.integral_gibbsAverage_mul (X := fun σ : Ω => (σ (w 0)).val (l 0)) (Y := H)
    (XY.freeState_gibbs b) (.of_continuous (siteTest (w 0) (l 0)).continuous)
    (.of_continuous (hW.mul (word_continuous (fun k : Fin n => l k.succ) fun k => w k.succ)))
    hfix).symm
  calc
    _ = ∫ σ, (σ (w 0)).val (l 0) * H σ ∂(XY.freeState b).toMeasure := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [Fin.prod_univ_succ,H]
      ring
    _ = _ := h
    _ = _ := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change centerMean b d (w 0) (l 0) σ * H σ = _
      unfold H
      ring

/-- Bound by the first absolute moment for an arbitrary separated word. -/
theorem outer_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (d : ℕ), 1 ≤ d →
    (8:ℝ) * d * m b ≤ 1 → ∀ (n : ℕ) (l : Fin n → Fin 2) (w : Fin n → Site) (A : Finset Site)
      (W : Ω → ℝ), Continuous W → DependsOn W (A : Set Site) →
      (∀ k, Disjoint (move (w k) (box d)) A) →
      (∀ j k, j ≠ k → Disjoint (move (w j) (box d)) (neighborhood (move (w k) (box d)))) →
      |∫ σ, W σ * ∏ k, (σ (w k)).val (l k) ∂(XY.freeState b).toMeasure| ≤
        (K * leg (XY.freeState b) d)^n * ∫ σ, |W σ| ∂(XY.freeState b).toMeasure := by
  obtain ⟨K,hK,h⟩ := Contact.spin_bound
  refine ⟨K,hK,?_⟩
  intro b d hd hm n
  let ν := (XY.freeState b).toMeasure
  let V := K * leg (XY.freeState b) d
  have hV : 0 ≤ V := mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  induction n with
  | zero =>
    intro l w A W hW _ _ _
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,pow_zero,one_mul]
    exact abs_integral_le_integral_abs
  | succ n ih =>
    intro l w A W hW hA hs hp
    have hsub (y : Site) : move y (box d) ⊆ neighborhood (move y (box d)) :=
      subset_neighborhood _
    rw [step b d hW hA l w (hs 0) fun k hk =>
      Finset.disjoint_left.mp (hp k.succ 0 (Fin.succ_ne_zero k)) (self_mem d _) (hsub _ hk)]
    have hq := centerMean_continuous b d (w 0) (l 0)
    have hb (σ : Ω) : |centerMean b d (w 0) (l 0) σ| ≤ V := h b (w 0) d hd hm σ (l 0)
    have hdep : DependsOn (fun σ => W σ * centerMean b d (w 0) (l 0) σ)
        ((A ∪ neighborhood (move (w 0) (box d)) : Finset Site) : Set Site) := fun σ τ he => by
      rw [Finset.coe_union] at he
      exact congrArg₂ (· * ·) (hA fun x hx => he x (Or.inl hx))
        (centerMean_depends b d (w 0) (l 0) fun x hx => he x (Or.inr hx))
    refine (ih (fun k => l k.succ) (fun k => w k.succ) _ _ (hW.mul hq) hdep ?_ ?_).trans ?_
    · intro k
      exact Finset.disjoint_union_right.mpr ⟨hs k.succ,hp k.succ 0 (Fin.succ_ne_zero k)⟩
    · exact fun j k hjk => hp j.succ k.succ fun he => hjk (Fin.succ_injective _ he)
    · rw [pow_succ,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hV _)
      rw [← integral_const_mul]
      refine integral_mono (hi (hW.mul hq).abs) ((hi hW.abs).const_mul V) fun σ => ?_
      change |W σ * centerMean b d (w 0) (l 0) σ| ≤ V * |W σ|
      rw [abs_mul,mul_comm V]
      exact mul_le_mul_of_nonneg_left (hb σ) (abs_nonneg _)

/-- Only the conditional mean of a local observable is read by outer spins. -/
theorem project_word (b : Length.Band) (D : Finset Site) (hW : Continuous W)
    (l : Fin n → Fin 2) (w : Fin n → Site) (hw : ∀ k, w k ∉ D) :
    (∫ σ, W σ * ∏ k, (σ (w k)).val (l k) ∂(XY.freeState b).toMeasure) =
      ∫ σ, Contact.project b D W σ * ∏ k, (σ (w k)).val (l k) ∂(XY.freeState b).toMeasure := by
  refine (Detect.integral_gibbsAverage_mul (X := W)
    (Y := fun σ => ∏ k, (σ (w k)).val (l k)) (XY.freeState_gibbs b) (.of_continuous hW)
    (.of_continuous (word_continuous l w)) fun σ η => ?_).symm
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [fillRegion,hw k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
