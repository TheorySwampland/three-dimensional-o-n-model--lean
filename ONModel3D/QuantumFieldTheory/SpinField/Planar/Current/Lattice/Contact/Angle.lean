module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Insertion
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The gradient of an angle along the lattice bonds

The integral of a gradient along a bond is the exact difference of the
angle at its two endpoints. A compactly supported angle has finitely
many nonzero values on the lattice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open scoped LineDeriv

variable {a : Spacing} {ξ : RealTest} {i : Fin 3} {x : Site}

/-- One derivative of a real test in a coordinate direction. -/
def gradient (ξ : RealTest) (i : Fin 3) : RealTest := ∂_{(Pi.single i 1 : Point 2)} ξ

theorem gradient_apply (ξ : RealTest) (i : Fin 3) (p : Point 2) :
    gradient ξ i p = fderiv ℝ ξ p (Pi.single i 1) := rfl

theorem gradient_compact (h : HasCompactSupport ⇑ξ) (i : Fin 3) :
    HasCompactSupport ⇑(gradient ξ i) :=
  h.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)

theorem position_step (a : Spacing) (x : Site) (i : Fin 3) :
    position a x + Pi.single i a.val = position a (x + Pi.single i 1) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [position, mul_add]
  · simp [position, h]

theorem single_eq_smul (i : Fin 3) (s : ℝ) : (Pi.single i s : Point 2) = s • Pi.single i 1 := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

theorem hasDerivAt_step (p : Point 2) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p + Pi.single i s) (Pi.single i 1 : Point 2) t := by
  have he : (fun s : ℝ => p + Pi.single i s) = fun s => p + s • (Pi.single i 1 : Point 2) :=
    funext fun s => congrArg (p + ·) (single_eq_smul i s)
  rw [he]
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const (Pi.single i 1 : Point 2)).const_add p

theorem continuous_step (p : Point 2) (i : Fin 3) :
    Continuous fun s : ℝ => p + (Pi.single i s : Point 2) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_step p i t).continuousAt

theorem hasDerivAt_bond (ξ : RealTest) (p : Point 2) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ξ (p + Pi.single i s)) (gradient ξ i (p + Pi.single i t)) t :=
  (ξ.differentiableAt.hasFDerivAt (x := p + Pi.single i t)).comp_hasDerivAt t
    (hasDerivAt_step p i t)

/-- No error is made when a gradient is integrated along a bond. -/
theorem bondAngle_gradient (a : Spacing) (i : Fin 3) (x : Site) (ξ : RealTest) :
    bondAngle a i x (gradient ξ i) =
      ξ (position a (x + Pi.single i 1)) - ξ (position a x) := by
  change ∫ t in Set.Icc 0 a.val, gradient ξ i (position a x + Pi.single i t) = _
  have hc : Continuous fun t : ℝ => gradient ξ i (position a x + Pi.single i t) :=
    (gradient ξ i).continuous.comp (continuous_step _ i)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le a.property.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_bond ξ _ i t)
      (hc.intervalIntegrable _ _), position_step, Pi.single_zero, add_zero]

/-- A compact region contains finitely many lattice positions. -/
theorem finite_sites (a : Spacing) {L : Set (Point 2)} (hL : IsCompact L) :
    {x : Site | position a x ∈ L}.Finite := by
  obtain ⟨M, _, hM⟩ := hL.isBounded.exists_pos_norm_le
  let N : ℤ := ⌈M / a.val⌉
  refine (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N).finite_toSet.subset ?_
  intro x hx
  refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j => ?_)
  have h := (norm_le_pi_norm (position a x) j).trans (hM _ hx)
  rw [position, Real.norm_eq_abs, abs_mul, abs_of_pos a.property] at h
  have hd := abs_le.mp (((le_div_iff₀' a.property).mpr h).trans (Int.le_ceil _))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩

/-- The values of a compactly supported angle on the lattice. -/
def angle (a : Spacing) (ξ : RealTest) (hξ : HasCompactSupport ⇑ξ) : Site →₀ ℝ :=
  Finsupp.ofSupportFinite (fun x => ξ (position a x))
    ((finite_sites a hξ).subset fun _ hx => subset_tsupport _ hx)

theorem angle_apply (a : Spacing) (ξ : RealTest) (hξ : HasCompactSupport ⇑ξ) (x : Site) :
    angle a ξ hξ x = ξ (position a x) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
