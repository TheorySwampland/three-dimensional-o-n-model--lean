module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel
public import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Calculus.MeanValue

/-! The scalar and magnetic insertions enter the two Ward equations with their own dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)


def ScaleWard : Prop :=
  ∀ {z : Config 2 m}, Function.Injective z →
    fderiv ℝ (A.H m v) z z + (∑ i, dimension d (v i)) * A.H m v z = 0

def SpecialWard : Prop :=
  ∀ {z : Config 2 m}, Function.Injective z →
    fderiv ℝ (A.H m v) z (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1 ∘ z) +
      (∑ i, dimension d (v i) * (2*z i 2)) * A.H m v z = 0

theorem weighted_constant {F W a b : ℝ → ℝ}
    (hF : ∀ s, HasDerivAt F (a s) s)
    (hW : ∀ s, HasDerivAt W (b s * W s) s)
    (h : ∀ s, a s + b s * F s = 0) (t : ℝ) :
    W 0 * F 0 = W t * F t := by
  have hz (s) : HasDerivAt (fun r => W r * F r) 0 s := by
    refine ((hW s).mul (hF s)).congr_deriv ?_
    linarith only [congrArg (W s * ·) (h s)]
  exact is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) 0 t

def pole : Point 2 := QFTInfra.CFT.axis 2

theorem pole_dot (z : Point 2) : pole ⬝ᵥ z = z 2 := by
  simp [pole,QFTInfra.CFT.axis,dotProduct,Pi.single_apply]

theorem pole_unit : sqLength pole = 1 := by
  rw [sqLength,pole_dot]
  simp [pole,QFTInfra.CFT.axis]

theorem pole_velocity : UniqueCFT.wardVector pole = Thermal.Exclusion.Delete.Exterior.Shell.velocity 1 := by
  funext z
  rw [UniqueCFT.wardVector,pole_dot,Thermal.Exclusion.Delete.Exterior.Shell.velocity,inv_one,one_smul,Stress.WardFlux.specialField,
    ← UniqueCFT.radius_sq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
