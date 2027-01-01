module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Bilinear
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Projection on the exterior of a finite box. The only positivity used in normalization is that of the original word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

theorem project_one (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (b : Ω → Y) (x : Ω) : constantCoeff (project univ q b W x) = 1 := by
  have hm : 0 < mass univ q b x := by
    exact sum_pos (fun y _ => hq y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [project_eq]
  simp only [map_sum,map_mul,constantCoeff_C,hW,mul_one]
  rw [kernel_sum,inv_mul_cancel₀ hm.ne']

theorem project_mul (q : Ω → ℝ) (f : Ω → Direction)
    (hv : ∀ x y, b x = b y → V x = V y) (x : Ω) :
    project univ q b (fun y => f y * V y) x = project univ q b f x * V x := by
  rw [project_eq,project_eq,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : b y = b x
  · rw [hv y x h,mul_assoc]
  simp [kernel,h]

theorem project_sub (q : Ω → ℝ) (b : Ω → Y) (f g : Ω → Direction) (x : Ω) :
    project univ q b (fun y => f y - g y) x =
      project univ q b f x - project univ q b g x := by
  simp only [project_eq,mul_sub,sum_sub_distrib]

theorem project_average (q : Ω → ℝ) (b : Ω → Y) (f : Ω → Direction) (x : Ω) :
    project univ q b f x = C (mass univ q b x)⁻¹ *
      average univ q (fun y => (if b y = b x then 1 else 0) * f y) := by
  unfold project mean
  refine congrArg (C (mass univ q b x)⁻¹ * ·) ?_
  rw [sum_filter,average]
  exact sum_congr rfl fun y _ => by split <;> simp

theorem project_project (hq : ∀ x, 0 < q x)
    (hb : ∀ x y, c x = c y → b x = b y) (f : Ω → Direction) (x : Ω) :
    project univ q b (project univ q c f) x = project univ q b f x := by
  rw [project_average,project_average q b f]
  congr 1
  exact (average_project (b := c) (fun z _ => (hq z).le) f
    (fun z => if b z = b x then 1 else 0) (fun z v h => by rw [hb z v h])).symm

def conditional (q : Ω → ℝ) (b : Ω → Y) (W f : Ω → Direction) (x : Ω) : Direction :=
  project univ q b (fun y => W y * f y) x * (project univ q b W x)⁻¹

theorem conditional_same (q : Ω → ℝ) (W f : Ω → Direction) {x y : Ω}
    (h : b x = b y) : conditional q b W f x = conditional q b W f y := by
  rw [conditional,conditional,project_const h univ q,project_const h univ q W]

theorem normalize (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (b : Ω → Y) (f : Ω → Direction) (x : Ω) :
    conditional q b W f x * project univ q b W x =
      project univ q b (fun y => W y * f y) x := by
  rw [conditional,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [project_one hq hW]; exact one_ne_zero),mul_one]

theorem weighted (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (b : Ω → Y) (f : Ω → Direction) (x : Ω) :
    project univ q b (fun y => W y * conditional q b W f y) x =
      project univ q b (fun y => W y * f y) x := by
  rw [project_mul (b := b) (V := conditional q b W f) q W (fun _ _ h => conditional_same q W f h),mul_comm,normalize hq hW]

theorem centered (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (b : Ω → Y) (f : Ω → Direction) (x : Ω) :
    project univ q b (fun y => W y * (f y - conditional q b W f y)) x = 0 := by
  simp only [mul_sub,project_sub,weighted hq hW,sub_self]

theorem weighted_tower (hq : ∀ x, 0 < q x) (hW : ∀ x, constantCoeff (W x) = 1)
    (hb : ∀ x y, c x = c y → b x = b y) (f : Ω → Direction) :
    conditional q b W (conditional q c W f) = conditional q b W f := by
  funext x
  have he : project univ q c (fun y => W y * conditional q c W f y) =
      project univ q c (fun y => W y * f y) := funext (weighted hq hW c f)
  unfold conditional
  exact congrArg (· * (project univ q b W x)⁻¹)
    ((project_project hq hb _ x).symm.trans ((congrArg (fun v => project univ q b v x) he).trans
      (project_project hq hb _ x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
