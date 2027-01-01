module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Paths
import Mathlib.Tactic.Ring

/-! Resolve the velocity into physical special directions
and retain the exact derivative of the angular cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport.Ward (variation variation_eq special)
open Equator.Quiet.Profile (gain)
open Source.Insertion (driveTest)

variable {F : Frame} {W L a : Point 2 → ℝ}

def edge (F : Frame) (W L : Point 2 → ℝ) (c y : Point 2) :=
  fderiv ℝ W y (speed c y) * gain F.ν F.t (exp (L y))

theorem shifted (hl : Differentiable ℝ L) (ha : Differentiable ℝ a) (c : Point 2)
    (r : ℝ) :
    generator c (L+r • a) = generator c L + r • transport c a := by
  funext y
  simp only [generator,transport,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    fderiv_add (hl y) ((ha y).const_smul r),fderiv_const_smul (ha y),
    _root_.smul_apply,_root_.add_apply]
  ring

theorem contract (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : DifferentiableAt ℝ W y) (hl : DifferentiableAt ℝ L y) (c : Point 2) :
    driveTest F (F.source W L) L (generator c L) y =
      (∑ i, c i * Equator.Quiet.Profile.Transport.Ward.variation F (special i) (F.source W L) L y) + edge F W L c y := by
  simp only [driveTest,Pi.mul_apply,generator,edge,variation_eq hν hW hl,
    speed_eq,scale_eq,map_sum,map_smul,smul_eq_mul,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fixed_edge (h : ∀ y, fderiv ℝ W y (speed q y) ≠ 0 → a y = 0) (r : ℝ)
    (F : Frame) (L : Point 2 → ℝ) : edge F W (L+r • a) q = edge F W L q := by
  funext y
  by_cases he : fderiv ℝ W y (speed q y) = 0
  · simp only [edge,he,zero_mul]
  simp only [edge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h y he,mul_zero,add_zero]

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
