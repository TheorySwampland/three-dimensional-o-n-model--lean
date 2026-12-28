module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! On the middle shells the insertion fits into its own cube. Keep
the radius of each spin cube at the scale of the closest pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed
open Thermal.Dose.Transport (magnet)
open Thermal.Exclusion.Wall.Response.Vector

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r h n : ℕ}
    {x : Fin n → Site} {y : Site}

private theorem separated (hr : h ≤ r)
    (hx : ∀ i j, i ≠ j → 20*(h:ℝ) < ‖x i - x j‖)
    (hy : ∀ i, 20*(r:ℝ) < ‖y - x i‖) :
    Gap.Compact.ApartAt (Fin.cons y x : Fin (n+1) → Site)
      (Fin.cons r (fun _ => h) : Fin (n+1) → ℕ) := by
  have hs : (h:ℝ) ≤ r := by exact_mod_cast hr
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (hij rfl)
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ,dist_eq_norm]
    linarith [hy j]
  · rename_i i
    rw [dist_comm]
    simp only [Fin.cons_zero,Fin.cons_succ,dist_eq_norm]
    linarith [hy i]
  · rename_i i j
    simp only [Fin.cons_succ,dist_eq_norm]
    linarith [hx i j (fun he => hij (congrArg Fin.succ he))]

theorem middle (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ {r h n : ℕ} {x : Fin n → Site} {y : Site} {X : Observable},
      2 ≤ h → h ≤ r → (∀ i j, i ≠ j → 20*(h:ℝ) < ‖x i - x j‖) →
      (∀ i, 20*(r:ℝ) < ‖y - x i‖) → IsBoundedObservable X →
      DependsOn X (box r : Set Site) → ∀ l : Fin n → Fin 2,
        |moment ν l x X y| ≤ A * prediction X r * (D * magnet ν h)^n := by
  obtain ⟨C,hC,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨W,hW,hw⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := spin_prediction_upper hν hW hw
  refine ⟨C,C*B,hC,by positivity,?_⟩
  intro r h n x y X hh hr hx hy hX hs l
  let F : Fin (n+1) → Observable := Fin.cons X (fun i => spin (l i))
  let q : Fin (n+1) → ℕ := Fin.cons r (fun _ => h)
  have hq (i) : 2 ≤ q i := by
    cases i using Fin.cases
    · exact hh.trans hr
    · exact hh
  have hF (i) : IsBoundedObservable (F i) := by
    cases i using Fin.cases
    · exact hX
    · exact coordinate_bounded 0 _
  have hS (i) : DependsOn (F i) (box (q i) : Set Site) := by
    cases i using Fin.cases
    · exact hs
    · exact spin_local _ _
  have hw := hc hq (separated hr hx hy) hF hS
  have he : Construction.Transfer.productWord ν F (Fin.cons y x) = moment ν l x X y := by
    unfold Construction.Transfer.productWord moment
    congr 1
    funext σ
    simp only [F, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,spin,
      QFTInfra.LatticeMaximalCorrelation.translate, add_zero]
    rfl
  rw [he,Fin.prod_univ_succ] at hw
  simp only [F,q,Fin.cons_zero,Fin.cons_succ] at hw
  have hp : ∏ i, prediction (spin (l i)) h ≤ (B * magnet ν h)^n := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => prediction_nonneg (spin (l i)) h) (fun i _ => hb h (by omega) (l i))
  exact hw.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (prediction_nonneg X r)) (pow_nonneg hC.le _)).trans_eq
    (by rw [pow_succ,mul_pow,mul_pow]; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
