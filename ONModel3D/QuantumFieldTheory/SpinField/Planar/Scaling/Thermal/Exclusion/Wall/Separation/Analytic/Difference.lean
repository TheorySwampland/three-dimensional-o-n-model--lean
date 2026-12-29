module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Iterate

/-! Uniform bounds for each fixed order of lattice differences.
The mirror estimates use only the undifferentiated insertion. At the
innermost scale one needs the price of the chosen difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Construction.Displacement (inBox_bounded differences differences_half
  stepCost stepCost_pos)
open NonGaussian.Threshold (free_at_chi)

variable {X : Observable} {I : List (Fin 3)} {a r n p h : ℕ} {B : ℝ}

theorem differences_bounded (hX : IsBoundedObservable X) (I : List (Fin 3)) :
    IsBoundedObservable (differences I X) := by
  induction I with
  | nil => exact hX
  | cons i I ih => exact Stress.Fixed.Shell.Slide.bounded_delta ih _

theorem differences_mirror (hX : IsBoundedObservable X)
    (ha : DependsOn X (box a : Set Site)) (hr : a+n ≤ r) (hp : 0 < r)
    (hi : I.length = n) (hh : 2*r ≤ h)
    (hm : ((h/2:ℕ):ℝ)^p * mirror (freeState betaChi) X (h/2) ≤ B) :
    (h:ℝ)^(p+n) * mirror (freeState betaChi) (differences I X) h ≤
      (4*stepCost*n)^n * 3^p * B := by
  have hu := differences_half free_at_chi (inBox_bounded _ hX ha) I
    (s := h) (by omega) (by omega)
  rw [hi] at hu
  have hv : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := stepCost_pos
  have he : (h:ℝ) ≤ 3 * ((h/2:ℕ):ℝ) := by exact_mod_cast (show h ≤ 3*(h/2) by omega)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h:ℝ)^(p+n))).trans ?_
  rw [pow_add,div_pow]
  have h₁ : (h:ℝ)^p * mirror (freeState betaChi) X (h/2) ≤ 3^p * B := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he p)
      (mirror_nonneg ..)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (4*stepCost*n)^n)).trans_eq (mul_assoc _ _ _).symm)
  field_simp

theorem differences_price (ht : Current.BoundedTwist) (p n : ℕ) :
    ∃ D > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ {a L : ℕ} {B : ℝ} {X : Observable}
      {I : List (Fin 3)}, a+n ≤ r → 2*r ≤ L → 0 ≤ B → I.length = n →
      IsBoundedObservable X → DependsOn X (box a : Set Site) →
      (r:ℝ)^(p+n) * prediction (differences I X) r ≤ B →
      (∀ h, r ≤ h → h ≤ L → (h:ℝ)^p * mirror (freeState betaChi) X h ≤ B) →
      (L:ℝ)^(p+n) * prediction (differences I X) L ≤ D * B := by
  obtain ⟨C,hC,hc⟩ := transfers free_at_chi ht (Nat.cast_nonneg (p+n) : (0:ℝ) ≤ _)
  have hk := stepCost_pos
  refine ⟨C*(1+(4*stepCost*n)^n*3^p),by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with r hr hp a L B X I ha hl hb hi hx hs h₀ hm
  have hd := ((inBox_bounded _ hx hs).differences free_at_chi I).enlarge
    (by omega : a+I.length ≤ r)
  have he := hr L hl _ (differences_bounded hx I) hd.dependsOn ((4*stepCost*n)^n * 3^p * B)
    (by positivity) (fun h hh hu => by
      rw [Real.rpow_natCast]
      exact differences_mirror hx hs ha hp hi hh (hm (h/2) (by omega) (by omega)))
  rw [Real.rpow_natCast,Real.rpow_natCast] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h₀ le_rfl) hC.le).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
