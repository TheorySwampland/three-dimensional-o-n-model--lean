module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Motion

/-! Differentiating a moving polarization by expanding it in the
nine coordinate matrices. The polarization dependence need only be
linear locally along the given path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

private theorem expand {f : Tensor → ℝ} (hf : IsLinearMap ℝ f) (A : Tensor) :
    f A = ∑ a, ∑ b, A a b * f (Matrix.single a b 1) := by
  let L : Tensor →ₗ[ℝ] ℝ := IsLinearMap.mk' _ hf
  have he (i j : Fin 3) : Matrix.single i j (A i j) =
      A i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h := congrArg L (Matrix.matrix_eq_sum_single A)
  simp only [he, map_sum, map_smul, smul_eq_mul] at h
  exact h

theorem moving {f : ℝ → Tensor → ℝ} {g : Tensor → ℝ}
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), IsLinearMap ℝ (f t))
    (hd : ∀ B, HasDerivAt (fun t => f t B) (g B) 0)
    {p : ℝ → Tensor} {q : Tensor}
    (hp : ∀ a b, HasDerivAt (fun t => p t a b) (q a b) 0) :
    HasDerivAt (fun t => f t (p t)) (g (p 0) + f 0 q) 0 := by
  have hfix : g (p 0) = ∑ a, ∑ b, p 0 a b * g (Matrix.single a b 1) := by
    refine (hd (p 0)).unique ?_
    have h : HasDerivAt (fun t => ∑ a, ∑ b, p 0 a b * f t (Matrix.single a b 1))
        (∑ a, ∑ b, p 0 a b * g (Matrix.single a b 1)) 0 :=
      HasDerivAt.fun_sum fun _ _ => HasDerivAt.fun_sum fun _ _ => (hd _).const_mul _
    exact h.congr_of_eventuallyEq (hl.mono fun _ ht => expand ht _)

  have hm : HasDerivAt (fun t => ∑ a, ∑ b, p t a b * f t (Matrix.single a b 1))
      (∑ a, ∑ b, (q a b * f 0 (Matrix.single a b 1) + p 0 a b * g (Matrix.single a b 1))) 0 :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hp a b).mul (hd _)
  rw [hfix, expand hl.self_of_nhds q, add_comm]
  simp only [Finset.sum_add_distrib] at hm
  exact hm.congr_of_eventuallyEq (hl.mono fun _ ht => expand ht _)

theorem moving_correlator_of_smooth (hs : Conservation.Smooth G) (ht : G.IsConservedTraceless)
    (hx : Radial.Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (j : Fin 3) :
    HasDerivAt (fun t => correlator G Δ i l (rotated j t u A) (move j t u) x)
      (fderiv ℝ (fun z => correlator G Δ i l A z x) u (specialField u j) +
        correlator G Δ i l (specialFrame u j * A - A * specialFrame u j) u x) 0 := by
  let f := fun t B => correlator G Δ i l B (move j t u) x
  let g := fun B => fderiv ℝ (fun z => correlator G Δ i l B z x) u (specialField u j)
  have hl : ∀ᶠ t in 𝓝 0, IsLinearMap ℝ (f t) := by
    have hmove := (move_deriv j u).continuousAt.tendsto
    rw [move_zero] at hmove
    filter_upwards [hmove.eventually (eventually_ne_nhds hu),
      ((continuous_radius.tendsto _).comp hmove).eventually_lt_const hr] with t h₁ h₂
    exact correlator_linear_of_stress (Δ := Δ) ht hx h₁ h₂ i l

  have hd (B : Tensor) : HasDerivAt (fun t => f t B) (g B) 0 := by
    have hs : ContDiffAt ℝ ∞ (fun z => correlator G Δ i l B z x) u :=
      (correlator_smooth_of_smooth (Δ := Δ) hs hx hu hr i l B).comp u (f := fun z => (z, x))
        (g := Function.uncurry (correlator G Δ i l B)) (by fun_prop)
    have hf : HasFDerivAt (fun z => correlator G Δ i l B z x)
        (fderiv ℝ (fun z => correlator G Δ i l B z x) u) (move j 0 u) := by
      rw [move_zero]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt 0 (f := fun t => move j t u) (move_deriv j u)
  have h := moving (p := fun t => rotated j t u A)
    (q := specialFrame u j * A - A * specialFrame u j) hl hd (rotated_deriv j u A)
  simp only [f, g, rotated_zero, move_zero] at h
  exact h

theorem moving_correlator (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (j : Fin 3) :
    HasDerivAt (fun t => correlator G Δ i l (rotated j t u A) (move j t u) x)
      (fderiv ℝ (fun z => correlator G Δ i l A z x) u (specialField u j) +
        correlator G Δ i l (specialFrame u j * A - A * specialFrame u j) u x) 0 :=
  moving_correlator_of_smooth (Δ := Δ) hc.smooth hc.stress hx hu hr i l A j

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
