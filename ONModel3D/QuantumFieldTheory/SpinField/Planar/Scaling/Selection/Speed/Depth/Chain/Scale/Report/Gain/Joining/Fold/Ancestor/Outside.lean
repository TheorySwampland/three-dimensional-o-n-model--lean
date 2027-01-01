module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional
import Mathlib.Tactic.Ring

/-! Tilt a whole box by its local terms. The remaining density only reads the exterior and has constant coefficient one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

def outside (q : Ω → ℝ) (b : Ω → Y) (V W : Ω → Direction) (x : Ω) : Direction :=
  project univ q b V x * (project univ q b W x)⁻¹

theorem outside_same (q : Ω → ℝ) (V W : Ω → Direction) {x y : Ω}
    (h : b x = b y) : outside q b V W x = outside q b V W y := by
  rw [outside,outside,project_const h univ q V,project_const h univ q W]

theorem outside_one (hq : ∀ x, 0 < q x) (hV : ∀ x, constantCoeff (V x) = 1)
    (hW : ∀ x, constantCoeff (W x) = 1) (b : Ω → Y) (x : Ω) :
    constantCoeff (outside q b V W x) = 1 := by
  rw [outside,map_mul,constantCoeff_inv,project_one hq hV,project_one hq hW,inv_one,mul_one]

theorem read_outside (hq : ∀ x, 0 < q x) (b : Ω → Y) (V W f : Ω → Direction) :
    average univ q (fun x => V x * conditional q b W f x) =
      average univ q (fun x => (outside q b V W x * W x) * f x) := by
  have hn : ∀ x ∈ univ, 0 ≤ q x := fun x _ => (hq x).le
  calc
    _ = average univ q (fun x => conditional q b W f x * V x) :=
      congrArg (average univ q) (funext fun _ => mul_comm _ _)
    _ = average univ q (fun x => conditional q b W f x * project univ q b V x) :=
      average_project (b := b) hn V (conditional q b W f) (fun _ _ h => conditional_same q W f h)
    _ = average univ q (fun x => outside q b V W x *
          project univ q b (fun z => W z * f z) x) := by
      refine congrArg (average univ q) (funext fun x => ?_)
      unfold conditional outside
      ring
    _ = average univ q (fun x => outside q b V W x * (W x * f x)) :=
      (average_project (b := b) hn (fun x => W x * f x) (outside q b V W)
        (fun _ _ h => outside_same q V W h)).symm
    _ = _ := congrArg (average univ q) (funext fun _ => (mul_assoc _ _ _).symm)

theorem read_error (hq : ∀ x, 0 < q x) (b : Ω → Y) (V W f : Ω → Direction) :
    average univ q (fun x => V x * f x) -
      average univ q (fun x => (outside q b V W x * W x) * f x) =
    average univ q (fun x => V x * (f x - conditional q b W f x)) := by
  rw [← read_outside hq]
  simp only [average,mul_sub,sum_sub_distrib]

theorem coefficient_read (q : Ω → ℝ) (V : Ω → Direction) (f : Ω → ℝ) (d : ℕ) :
    coeff d (average univ q (fun x => V x * C (f x))) =
      ∑ x, q x * f x * coeff d (V x) := by
  simp only [average,map_sum,coeff_C_mul,coeff_mul_C]
  exact sum_congr rfl fun _ _ => by ring

theorem coefficient_error (hq : ∀ x, 0 < q x) (b : Ω → Y) (V W : Ω → Direction)
    (f : Ω → ℝ) (d : ℕ) :
    (∑ x, q x * f x * coeff d (V x)) -
      ∑ x, q x * f x * coeff d (outside q b V W x * W x) =
      coeff d (average univ q (fun x => V x *
        (C (f x) - conditional q b W (fun y => C (f y)) x))) := by
  have he := congrArg (coeff d) (read_error hq b V W (fun y => C (f y)))
  rw [map_sub,coefficient_read,coefficient_read] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
