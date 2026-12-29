module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! The aperture interval below an interior label has positive mass.
It bounds the signed radial speed at that label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Power (law support probability)

theorem budget_one (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) : 1 ≤ budget (entropy ν) p x t :=
  ((le_add_of_nonneg_right (action_nonneg hν hp hx t)).trans
    (le_add_of_nonneg_right (reserve_pos hν hx t))).trans
    (le_add_of_nonneg_right (abs_nonneg _))

theorem driver_le (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    |driver (entropy ν) p x t| ≤ budget (entropy ν) p x t :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one
    (action_nonneg hν hp hx t)) (reserve_pos hν hx t))

theorem action_le (hν : IsFreeBoundaryState betaChi ν) (_hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    action (entropy ν) p x t ≤ budget (entropy ν) p x t :=
  ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (reserve_pos hν hx t))).trans
    (le_add_of_nonneg_right (abs_nonneg _))

theorem angle_le (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    angleRate (entropy ν) p (t,x) ≤ budget (entropy ν) p x t :=
  (le_add_of_nonneg_left (add_nonneg (retained_nonneg hν p t)
    (Solo.work_positive hν hp hx t))).trans (action_le hν hp hx t)

private theorem isolate {G U R A W D v : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ A) (hw : 0 ≤ W)
    (hv : v ∈ Ioc (0:ℝ) 1) (hl : 0 ≤ G+4*R) (hd : D = π*U + 2*π*W)
    (hu : v*(G+4*R) ≤ U+4*R) :
    v*|G| ≤ 8*(1+A+R+|D|) := by
  have h : U ≤ |D| := by
    rcases le_total U 0 with h|h
    · exact h.trans (abs_nonneg _)
    have hu' := mul_le_mul_of_nonneg_right pi_gt_three.le h
    exact (show U ≤ D by linarith only [hd,hu',h,mul_nonneg pi_pos.le hw]).trans (le_abs_self _)
  rw [← abs_of_pos hv.1,← abs_mul,abs_le]
  have hm := mul_nonneg hv.1.le hr
  have hh := mul_le_of_le_one_left hr hv.2
  constructor <;> linarith only [ha,hr,h,hu,mul_nonneg hv.1.le hl,hm,hh,abs_nonneg D]

theorem slope_bound (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (exp x)) (t : ℝ) :
    |freeSlope (entropy ν) b t| ≤ 8*(b/exp x)^(-p)*budget (entropy ν) p x t := by
  let _ := probability hp
  let v := b/exp x
  let G := fun z => freeSlope (entropy ν) (exp x*z) t
  let R := reserve (entropy ν) x t
  have hv : v ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb.1 (exp_pos _),(div_le_one (exp_pos _)).mpr hb.2⟩
  have hm : AntitoneOn G (Ioc 0 1) := fun _ hl _ hu h =>
    order hν t (time_aperture hx hl) (time_aperture hx hu)
      (mul_le_mul_of_nonneg_left h (exp_pos _).le)

  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ G z + 4*R := by
    have hh := hm hz (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hz.2
    have hg : G 1 = freeSlope (entropy ν) (exp x) t := by simp [G]
    rw [hg] at hh
    exact neg_le_iff_add_nonneg.mp ((slope_floor hν hx t).trans hh)
  have hi : Integrable G (Potential.Power.law p) := Solo.Reserve.slope_integrable hν hp hx t
  have h := «prefix» hp hv (hi.add (integrable_const (4*R))) hn
    (fun _ h₁ _ h₂ h₃ => add_le_add (hm h₁ h₂ h₃) le_rfl)
  simp only [Pi.add_apply] at h
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have hb' : v^p ∈ Ioc (0:ℝ) 1 :=
    ⟨rpow_pos_of_pos hv.1 _,rpow_le_one hv.1.le hv.2 hp.le⟩
  have hs := isolate (reserve_pos hν hx t) (action_nonneg hν hp hx t)
    (Solo.work_positive hν hp hx t) hb' (hn v hv) (driver_eq hν hp hx t) h
  have hg : G v = freeSlope (entropy ν) b t := by
    unfold G v
    rw [mul_div_cancel₀ _ (exp_pos _).ne']
  rw [hg] at hs
  change v^p*|freeSlope (entropy ν) b t| ≤ 8*budget (entropy ν) p x t at hs
  rw [rpow_neg hv.1.le,mul_comm 8,mul_assoc]
  exact (le_inv_mul_iff₀ hb'.1).mpr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
