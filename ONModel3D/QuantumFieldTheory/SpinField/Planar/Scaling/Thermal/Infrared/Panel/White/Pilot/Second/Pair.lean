module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch
import ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import ONModel3D.StatisticalMechanics.Specification
import Mathlib.Tactic.Ring

/-! For one arbitrary exterior spin configuration, update two
separated sites in disjoint interior cubes. The outer conditioning
changes neither of the two one-site bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open Thermal.Dose (arm_translate)
open Equator.Window
open Prediction (siteTest site_local gap)
open scoped InnerProductSpace

variable {x y : Site} {r l d : ℕ} {b : Length.Band}

private theorem exterior (β : ℝ) {D E : Finset Site} (h : D ⊆ E) (σ : SpinConfiguration 2)
    (F G : C(SpinConfiguration 2,ℝ)) (hG : ∀ σ η, G (fillRegion D σ η) = G σ) :
    (∫ τ, F τ * G τ ∂(updateLaw β E σ).toMeasure) =
      ∫ τ, resample β D F τ * G τ ∂(updateLaw β E σ).toMeasure := by
  let Z : C(SpinConfiguration 2,ℝ) := ⟨_, continuous_resample β D F⟩
  change (∫ τ, (F * G) τ ∂(updateLaw β E σ).toMeasure) =
      ∫ τ, (Z * G) τ ∂(updateLaw β E σ).toMeasure
  rw [integral_updateLaw, integral_updateLaw, integral_resample_of_subset β h σ (F * G)]
  congr 1
  ext τ
  exact ExternalField.resample_mul_exterior β D F G hG τ

private theorem coord (b : Length.Band) {D : Finset Site} (ha : move x (box r) ⊆ D)
    (hb : move y (box r) ⊆ D) (h : 2*r+1 < gap x y) (σ : SpinConfiguration 2) (i : Fin 2) :
    (∫ τ, (τ x).val i * (τ y).val i ∂(updateLaw b D σ).toMeasure) ≤ Dose.arm b (box r) 0 ^ 2 := by
  let A := move x (box r)
  let B := move y (box r)
  let f := siteTest x i
  let g := siteTest y i
  let P : C(SpinConfiguration 2,ℝ) := ⟨_, continuous_resample b A f⟩
  have hd := Finset.disjoint_left.mp (Probe.separated h)
  have hy : y ∉ A := fun hy => hd (subset_neighborhood _ hy) (Probe.center y r)
  have hg (τ : SpinConfiguration 2) (η : Pattern 2 A) : g (fillRegion A τ η) = g τ := by
    change (fillRegion A τ η y).val i = (τ y).val i
    simp [fillRegion,hy]
  have hP (τ : SpinConfiguration 2) (η : Pattern 2 B) : P (fillRegion B τ η) = P τ := by
    apply site_local b (Probe.center x r)
    intro z hz
    exact dite_eq_right (hd hz)
  refine (exterior b ha σ f g hg).trans_le ?_
  change (∫ τ, P τ * g τ ∂(updateLaw b D σ).toMeasure) ≤ _
  simp_rw [mul_comm (P _) (g _)]
  rw [exterior b hb σ g P hP]
  have hh (z : Site) (τ : SpinConfiguration 2) :
      |resample b (move z (box r)) (siteTest z i) τ| ≤ Dose.arm b (box r) 0 :=
    (Probe.site_bound (Length.in_band b.property).1.le (Probe.center z r) i τ).trans
      (arm_translate b (box r) z).le
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Dose.arm b (box r) 0 ^ 2) ?_).trans_eq (by simp)
  refine ae_of_all _ fun τ => ?_
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (hh y τ) (hh x τ) (abs_nonneg _) ((abs_nonneg _).trans (hh y τ))

theorem pair_separated (b : Length.Band) {D : Finset Site} (ha : move x (box r) ⊆ D)
    (hb : move y (box r) ⊆ D) (h : 2*r+1 < gap x y) (σ : SpinConfiguration 2) :
    Dose.pair (updateLaw b D σ) x y ≤ 2 * Dose.arm b (box r) 0 ^ 2 := by
  have hi (i : Fin 2) : Integrable (fun τ : SpinConfiguration 2 => (τ x).val i * (τ y).val i)
      (updateLaw b D σ).toMeasure :=
    ((siteTest x i).continuous.mul (siteTest y i).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [Dose.pair]
  have he (τ : SpinConfiguration 2) : ⟪(τ x).val, (τ y).val⟫_ℝ =
      ∑ i : Fin 2, (τ x).val i * (τ y).val i := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact (Finset.sum_le_sum (fun i _ => coord b ha hb h σ i)).trans_eq (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
