module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Envelope

/-! Represent a finite signed reading on a smaller box without estimating its density pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}

def shadow (p : Law X) (a : Y → X) (w : Y → Direction) (x : X) : Direction :=
  C ((p.mass x)⁻¹) * ∑ y, if a y = x then w y else 0

theorem shadow_read (p : Law X) (a : Y → X) (w : Y → Direction) (g : X → Direction) :
    reading p (shadow p a w) g = ∑ y, w y * g (a y) := by
  unfold reading average shadow
  have he (x : X) : (C (p.mass x) : Direction)*C ((p.mass x)⁻¹) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (p.positive x).ne',map_one]
  simp_rw [← mul_assoc,he,one_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

def pair (u : (X → Direction) → Direction) (f : X → ℝ) (g : X → Direction) :=
  u (fun x => g x * C (f x))*u (fun _ => 1)-u g*u (fun x => C (f x))

theorem shadow_pair (p : Law X) (a : Y → X) (w : Y → Direction) (f : X → ℝ) (g : X → Direction) :
    covariance p (shadow p a w) f g = pair (fun v => ∑ y, w y*v (a y)) f g := by
  simp only [covariance,pair,shadow_read]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
