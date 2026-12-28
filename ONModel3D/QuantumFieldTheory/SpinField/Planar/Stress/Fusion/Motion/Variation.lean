module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Turn

/-!
# Differentiating a moving polarization

Subtract the constant initial matrix first. In each matrix entry the
coefficient of the remaining term vanishes at zero, leaving exactly
the pairing with the derivative of the matrix.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff
open Matrix

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

namespace Motion

private theorem expansion (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l A u x =
      ∑ j, ∑ k, A j k * correlator G Δ i l (Matrix.single j k 1) u x := by
  let F := (correlator_linear hg hx hu hr i l).mk' _
  change F A = ∑ j, ∑ k, A j k * F (Matrix.single j k 1)
  have he : A = ∑ j, ∑ k, A j k • Matrix.single j k (1 : ℝ) := by
    simp only [smul_single, smul_eq_mul, mul_one]
    exact matrix_eq_sum_single _
  exact (congrArg F he).trans (by simp only [map_sum, map_smul, smul_eq_mul])

private theorem entry_derivative {f : ℝ → Tensor} {A : Tensor} (ha : HasDerivAt f A 0)
    (j k : Fin 3) :
    HasDerivAt (fun r => f r j k) (A j k) 0 :=
  open scoped Matrix.Norms.Operator in
  (entryLinearMap ℝ ℝ j k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha

theorem varying_derivative (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) {f : ℝ → Tensor} {A : Tensor} {p : ℝ → Point 2}
    (ha : HasDerivAt f A 0) (hp : HasDerivAt p u 0)
    (hu : p 0 ≠ 0) (hr : radius (p 0) < 1) :
    HasDerivAt (fun r => correlator G Δ i l (f r) (p r) x)
      (fderiv ℝ (fun v => correlator G Δ i l (f 0) v x) (p 0) u +
        correlator G Δ i l A (p 0) x) 0 := by
  let C (B : Tensor) (r : ℝ) := correlator G Δ i l B (p r) x
  have hC (B) : HasDerivAt (C B)
      (fderiv ℝ (fun v => correlator G Δ i l B v x) (p 0) u) 0 :=
    (correlator_left hg hx hu hr i l B).hasFDerivAt.comp_hasDerivAt 0 hp
  have he (j k : Fin 3) : HasDerivAt
      (fun r => (f r j k - f 0 j k) * C (Matrix.single j k 1) r)
      (A j k * C (Matrix.single j k 1) 0) 0 := by
    simpa only [sub_self, zero_mul, add_zero] using
      ((entry_derivative ha j k).sub_const (f 0 j k)).fun_mul (hC (Matrix.single j k 1))

  have hd := (hC (f 0)).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => he j k)
  rw [expansion hg hx hu hr i l A]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hp.continuousAt.tendsto.eventually_ne hu,
    ((continuous_radius.tendsto _).comp hp.continuousAt.tendsto).eventually_lt_const hr]
    with r hn hr'
  change correlator G Δ i l (f r) (p r) x =
    correlator G Δ i l (f 0) (p r) x + ∑ j, ∑ k, (f r j k - f 0 j k) *
      correlator G Δ i l (Matrix.single j k 1) (p r) x
  rw [expansion hg hx hn hr' i l (f r), expansion hg hx hn hr' i l (f 0)]
  simp only [sub_mul, Finset.sum_sub_distrib, add_sub_cancel]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
