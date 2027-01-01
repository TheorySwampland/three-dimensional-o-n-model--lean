module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense

/-! Use a homogeneous covariance numerator so scalar cancellation does not require inverting a truncated density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}


def covariance (p : Law X) (U : X → Direction) (f : X → ℝ) (g : X → Direction) :=
  reading p U (fun x => g x * C (f x)) * reading p U (fun _ => 1) -
    reading p U g * reading p U (fun x => C (f x))

theorem subtract (p : Law X) (U g h : X → Direction) :
    reading p U (g-h) = reading p U g - reading p U h := by
  simp only [reading,average,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem left_factor (p : Law X) (U g : X → Direction) (a : Direction) :
    reading p U (fun x => a * g x) = a * reading p U g := by
  simp only [reading,average,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem covariance_sub (p : Law X) (U : X → Direction) (f : X → ℝ) (g h : X → Direction) :
    covariance p U f (g-h) = covariance p U f g - covariance p U f h := by
  have he : (fun x => (g-h) x * C (f x)) =
      (fun x => g x * C (f x)) - (fun x => h x * C (f x)) := by
    funext x
    exact sub_mul _ _ _
  rw [covariance,covariance,covariance,he,subtract,subtract]
  ring

theorem covariance_constant (p : Law X) (U : X → Direction) (f : X → ℝ) (a : Direction) :
    covariance p U f (fun _ => a) = 0 := by
  have he := left_factor p U (fun _ => 1) a
  simp only [mul_one] at he
  rw [covariance,left_factor,he]
  ring

theorem erase (p : Law X) (U : X → Direction) (f : X → ℝ) (g h : X → Direction) (a : Direction) :
    covariance p U f (fun x => g x - (h x + a)) = covariance p U f g - covariance p U f h := by
  have he : (fun x => g x - (h x + a)) = g-h-(fun _ => a) := by
    funext x
    exact (sub_sub _ _ _).symm
  rw [he,covariance_sub,covariance_constant,sub_zero,covariance_sub]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
