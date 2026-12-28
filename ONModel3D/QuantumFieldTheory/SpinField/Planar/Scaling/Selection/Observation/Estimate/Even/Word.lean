module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Functional
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The free-wall prediction of a separated product of labeled spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : Observable} {l r k : ℕ} {x : Site} {C q : ℝ}

open Thermal.Dose.Transport (magnet magnet_pos)
open Thermal.Exclusion.Wall.Response.Vector (spin_prediction_upper)
open StatisticalMechanics.PhaseDiagram

variable {n h : ℕ}

theorem word_bounded (k : Fin n → Fin 2) (x : Fin n → Site) :
    IsBoundedObservable (fun σ => ∏ i, (σ (x i)).val (k i)) :=
  IsBoundedObservable.prod (fun i σ => (σ (x i)).val (k i))
    (fun i => coordinate_bounded (x i) (k i))

theorem word_depends (k : Fin n → Fin 2) (x : Fin n → Site) (hx : ∀ i, x i ∈ box (l/4)) :
    DependsOn (fun σ : SpinConfiguration 2 => ∏ i, (σ (x i)).val (k i)) (box l : Set Site) := by
  intro σ τ he
  exact Finset.prod_congr rfl fun i _ => congrArg (fun s : Spin 2 => s.val (k i))
    (he (x i) (Critical.Cut.box_subset (Nat.div_le_self _ 4) (hx i)))

private theorem unit_bound (k : Fin n → Fin 2) (x : Fin n → Site) (hl : 0 < l) :
    prediction (fun σ => ∏ i, (σ (x i)).val (k i)) l ≤ 1 := by
  have hb := word_bounded k x
  apply (prediction_le_integral hl hb.1 (hb.integrable _)).trans
  have hu : ∀ σ : SpinConfiguration 2, |∏ i, (σ (x i)).val (k i)| ≤ 1 := by
    intro σ
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => Arm.Band.Disk.coordinate_le ..)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (hb.integrable (freeCube l)).abs (integrable_const (1:ℝ)) hu

/-- Separated spin factors can be exposed inside the large free
cube at one quarter of their separation unit. -/
private theorem long_word (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hp : Thermal.Exclusion.Wall.Prediction.Pin C) {B : ℝ}
    (hB : 0 < B) (hb : ∀ s : ℕ, 1 ≤ s → ∀ i : Fin 2,
      prediction (fun σ => (σ 0).val i) s ≤ B * magnet ν s)
    (k : Fin n → Fin 2) (x : Fin n → Site) (hh : 4 ≤ h) (hl : 16*h ≤ l)
    (hx : ∀ i, x i ∈ box (l/4)) (hs : ∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖x i - x j‖) :
    prediction (fun σ => ∏ i, (σ (x i)).val (k i)) l ≤
      (C * (B * 512)) ^ n * magnet ν h ^ n := by
  let t := h/4
  have ht : 1 ≤ t := by unfold t; omega
  have he : 4*t ≤ h := by unfold t; omega
  have ha : Compact.ApartAt x (fun _ => t) := by
    intro i j hij
    rw [dist_eq_norm]
    have hu : 4*(t:ℝ) ≤ h := by exact_mod_cast he
    have hv : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
    linarith only [hu,hv,hs i j hij]
  let F (i : Fin n) : Observable := fun σ => (σ 0).val (k i)
  have hr (i) : StatisticalMechanics.move (x i) (box (4*t)) ⊆ box (l-1) :=
    Shell.Arm.move_subset (hx i) (by omega)
  have hf (i) : DependsOn (F i) (box t : Set Site) :=
    fun _ _ e => congrArg (fun s : Spin 2 => s.val (k i)) (e 0 (WallGate.origin_mem t))
  have hm := Thermal.Exclusion.Wall.Response.Vector.Face.magnet_le hν ht
    (show t ≤ h by omega) (show h ≤ 64*t by unfold t; omega)
  have hu (i) : prediction (F i) t ≤ B * 512 * magnet ν h :=
    (hb t ht (k i)).trans ((mul_le_mul_of_nonneg_left hm hB.le).trans_eq (mul_assoc ..).symm)
  have hword := Infinity.product_price ha (fun _ => ht) (by omega : 0 < l)
    hr hC (fun _ => hp _ ht) (fun i => coordinate_bounded 0 (k i)) hf
  have hw : boxWord x F = fun σ => ∏ i, (σ (x i)).val (k i) := by
    funext σ
    simp only [boxWord,F,QFTInfra.Lattice.MaximalCorrelation.translate,add_zero]
  rw [← hw]
  refine hword.trans ((mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => prediction_nonneg (F i) t) (fun i _ => hu i))
    (pow_nonneg hC.le n)).trans_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← mul_assoc,← mul_pow]

/-- A common bound for all word lengths, colors, and separation units.
At the three shortest units the uniform spin bound is sufficient. -/
theorem word_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n l h : ℕ} (k : Fin n → Fin 2) (x : Fin n → Site),
      1 ≤ h → 16*h ≤ l → (∀ i, x i ∈ box (l/4)) →
      (∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖x i - x j‖) →
      prediction (fun σ => ∏ i, (σ (x i)).val (k i)) l ≤ C ^ n * magnet ν h ^ n := by
  obtain ⟨C,hC,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := spin_prediction_upper hν hC hp
  have hm := magnet_pos hν (show 0 < 1 by decide)
  let D := max (C*(B*512)) (512 / magnet ν 1)
  refine ⟨D,lt_max_of_lt_left (by positivity),?_⟩
  intro n l h k x hh hl hx hs
  have ht := magnet_pos hν hh
  by_cases he : 4 ≤ h
  · exact (long_word hν hC hp hB hb k x he hl hx hs).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left ..) n)
        (pow_nonneg ht.le _))
  have hd : 1 ≤ D * magnet ν h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
    rw [div_mul_eq_mul_div,one_le_div hm]
    exact Thermal.Exclusion.Wall.Response.Vector.Face.magnet_le hν le_rfl hh (by omega)
  rw [← mul_pow]
  exact (unit_bound k x (by omega)).trans (one_le_pow₀ hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
