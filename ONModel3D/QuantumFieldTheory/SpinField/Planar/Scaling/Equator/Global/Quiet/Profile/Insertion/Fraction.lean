module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Point
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! Exact positive cell coefficients of the magnetic sensor.
On a finite covering box these sum to one, with no approximation
of the smooth density by sampled values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)
open Rigid.Special.Source.Insertion (kernel_nonneg kernel_integrable kernel_unit)

variable {F : Frame} {x : Point 2} {D : Finset Site} {z : Site}

def Covers (F : Frame) (x : Point 2) (D : Finset Site) : Prop :=
  ∀ z, dist (F.position z) x ≤ F.ρ + exp (-F.t) → z ∈ D

theorem covers_box {n : ℕ} (h : (‖x‖ + F.ρ + exp (-F.t)) * exp F.t ≤ n) :
    F.Covers x (box n) := by
  intro z hz
  rw [mem_box_norm]
  refine le_trans ?_ h
  rw [← div_le_iff₀ (exp_pos _),← position_norm]
  have he := dist_triangle (F.position z) x 0
  rw [dist_zero_right,dist_zero_right] at he
  linarith only [he,hz]

def portion (F : Frame) (x : Point 2) (z : Site) (y : Point 2) :=
  if Collision.cell (spacing F.t) (x-y) = z then kernel F.ρ y else 0

def fraction (F : Frame) (x : Point 2) (z : Site) := ∫ y, F.portion x z y

theorem portion_measurable (F : Frame) (z : Site) :
    Measurable (fun a : Point 2 × Point 2 => F.portion a.1 z a.2) := by
  have hm : Measurable (fun a : Point 2 × Point 2 => Collision.cell (spacing F.t) (a.1-a.2)) :=
    (Collision.measurable_cell (spacing F.t)).comp (measurable_fst.sub measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
    ((kernel_smooth _).continuous.measurable.comp measurable_snd) measurable_const

theorem fraction_measurable (F : Frame) (z : Site) :
    Measurable (fun x => F.fraction x z) :=
  (F.portion_measurable z).stronglyMeasurable.integral_prod_right'.measurable

theorem portion_mem (hρ : 0 < F.ρ) (x : Point 2) (z : Site) (y : Point 2) :
    F.portion x z y ∈ Icc 0 (kernel F.ρ y) := by
  unfold portion
  have h := kernel_nonneg hρ y
  split
  · exact ⟨h,le_rfl⟩
  exact ⟨le_rfl,h⟩

theorem portion_integrable (hρ : 0 < F.ρ) (x : Point 2) (z : Site) :
    Integrable (F.portion x z) := by
  have hm : Measurable (F.portion x z) :=
    (F.portion_measurable z).comp (measurable_const.prodMk measurable_id)
  refine (kernel_integrable hρ).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (portion_mem hρ x z y).1]
  exact (portion_mem hρ x z y).2

theorem fraction_mem (hρ : 0 < F.ρ) (x : Point 2) (z : Site) :
    F.fraction x z ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg fun y => (portion_mem hρ x z y).1,
   (integral_mono (portion_integrable hρ x z) (kernel_integrable hρ)
      fun y => (portion_mem hρ x z y).2).trans_eq (kernel_unit hρ)⟩

theorem fraction_zero (hρ : 0 < F.ρ) (hz : F.ρ + exp (-F.t) < dist (F.position z) x) :
    F.fraction x z = 0 := by
  have hh : F.portion x z = 0 := by
    funext y
    unfold portion
    split
    next e =>
      subst z
      by_contra h
      exact hz.not_ge (cell_near hρ h x)
    next => rfl
  rw [fraction,hh]
  exact integral_zero _ _

theorem expand (hρ : 0 < F.ρ) (hD : F.Covers x D) (g : Site → ℝ) :
    (∫ y, kernel F.ρ y * g (Collision.cell (spacing F.t) (x-y))) =
      ∑ z ∈ D, F.fraction x z * g z := by
  let f (z : Site) (y : Point 2) := F.portion x z y * g z
  have hi (z : Site) (_ : z ∈ D) : Integrable (f z) := (portion_integrable hρ x z).mul_const _
  rw [show (∑ z ∈ D, F.fraction x z * g z) = ∫ y, ∑ z ∈ D, f z y by
    rw [integral_finsetSum D hi]
    simp only [f,integral_mul_const,fraction]]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change kernel F.ρ y * g (Collision.cell (spacing F.t) (x-y)) = ∑ z ∈ D, f z y
  by_cases h : kernel F.ρ y = 0
  · simp [f,portion,h]
  rw [Finset.sum_eq_single_of_mem _ (hD _ (cell_near hρ h x))]
  · simp [f,portion]
  intro z _ hz
  simp [f,portion,Ne.symm hz]

theorem fraction_sum (hρ : 0 < F.ρ) (hD : F.Covers x D) :
    ∑ z ∈ D, F.fraction x z = 1 := by
  simpa only [mul_one,kernel_unit hρ] using (expand hρ hD (fun _ => 1)).symm

theorem point_sum (hρ : 0 < F.ρ) (hD : F.Covers x D) (σ : SpinConfiguration 2) :
    F.point x σ = ∑ z ∈ D, F.fraction x z * ((σ z).val 0 / amp F.ν F.t) :=
  expand hρ hD (fun z => (σ z).val 0 / amp F.ν F.t)

theorem point_support (hρ : 0 < F.ρ) (hD : F.Covers x D) :
    DependsOn (F.point x) (D : Set Site) := by
  intro σ τ h
  rw [point_sum hρ hD σ,point_sum hρ hD τ]
  exact Finset.sum_congr rfl fun z hz => by rw [h z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
