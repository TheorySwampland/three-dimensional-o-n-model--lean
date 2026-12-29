module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Probe.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! A mixed insertion of degree three picks up one additional factor of
the spatial scale when differentiated. The reflected probe is dilated by
the same factor as the insertion point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

theorem divergence_dilate (Q : FieldLaw 2) (r : ℝ) (hr : 0 < r) {F F' : Entries}
    (hscale : ∀ (p : Probe) (i j : Fin 3) (x : Point 2),
      Function.Injective (Fin.cons x p.position) →
      F' p.n p.label p.position i j x =
        r^3 * factor Q r p * F p.n p.label (r • p.position) i j (r • x))
    (hF : ∀ (p : Probe) (i j : Fin 3) (x : Point 2),
      Function.Injective (Fin.cons x p.position) →
      DifferentiableAt ℝ (F p.n p.label p.position i j) x)
    (t : ℝ) (ht : 0 < t) (p : Probe) :
    divergence F' t p = ((r^4 * factor Q r p : ℝ) : ℂ) * divergence F (r*t) (p.dilate r hr) := by
  let x := axisPoint (-t)
  let p' := p.dilate r hr
  have hx : r • x = axisPoint (-(r*t)) := by
    change r • (Pi.single (0 : Fin 3) (-t) : Point 2) = Pi.single 0 (-(r*t))
    rw [← Pi.single_smul, smul_eq_mul, mul_neg]
  have hnear : ∀ᶠ y in 𝓝 x, Function.Injective (Fin.cons y p.position) := by
    have hcont : Continuous fun y => (Fin.cons y p.position : Config 2 (p.n+1)) := by
      refine continuous_pi fun i => ?_
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_id' : Continuous fun y : Point 2 => y)
      | succ i => simpa only [Fin.cons_succ] using
          (continuous_const : Continuous fun _ : Point 2 => p.position i)
    exact ((Stress.Fixed.Construction.isOpen_injective_config _).preimage hcont).eventually_mem
      (p.separated ht)
  have hder (i : Fin 3) :
      fderiv ℝ (F' p.n p.label p.position i 0) x (Rotation.axis i) =
        (r^4 * factor Q r p) *
          fderiv ℝ (F p'.n p'.label p'.position i 0) (axisPoint (-(r*t))) (Rotation.axis i) := by
    let g := F p'.n p'.label p'.position i 0
    have hg : DifferentiableAt ℝ g (r • x) := by
      rw [hx]
      exact hF p' i 0 _ (p'.separated (mul_pos hr ht))
    have hcomp : DifferentiableAt ℝ (fun y : Point 2 => g (r • y)) x :=
      hg.comp x (differentiableAt_id.const_smul r)
    have heq : F' p.n p.label p.position i 0 =ᶠ[𝓝 x]
        fun y => r^3 * factor Q r p * g (r • y) :=
      hnear.mono fun y hy => hscale p i 0 y hy
    rw [heq.fderiv_eq, fderiv_const_mul hcomp, fderiv_comp_smul, hx]
    simp only [g, smul_apply, smul_eq_mul]
    ring
  unfold divergence
  change ((-(∑ i, fderiv ℝ (F' p.n p.label p.position i 0) x (Rotation.axis i)) : ℝ) : ℂ) =
    ((r^4 * factor Q r p : ℝ) : ℂ) *
      ((-(∑ i, fderiv ℝ (F p'.n p'.label p'.position i 0) (axisPoint (-(r*t)))
        (Rotation.axis i)) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul]
  apply congrArg (fun a : ℝ => (a : ℂ))
  simp only [hder, ← Finset.mul_sum, mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
