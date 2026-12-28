module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Jet

/-!
# Infinitesimal dilation at the reflected word

Taking the derivative at dilation one leaves the interior weights
after adding the exterior magnetic dimension.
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

private theorem scaling_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ => f (t • y)) (fderiv ℝ f y y) 1 := by
  have hi : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
  have hh : HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) := by
    simpa using hf.hasFDerivAt
  exact hh.comp_hasDerivAt 1 hi

private theorem scaling_weight (a : ℝ) : HasDerivAt (fun t : ℝ => t ^ a) a 1 := by
  simpa only [Real.one_rpow, mul_one, one_mul] using
    Real.hasDerivAt_rpow_const (x := 1) (p := a) (Or.inl one_ne_zero)

theorem Motion.frame_one (t : ℝ) (x : Config 2 n) : Motion.frame t 1 x = t • x := by
  funext j
  rw [Motion.frame, one_mulVec, Pi.smul_apply]

theorem dilation_correlator (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    fderiv ℝ (correlator G Δ i l A u) x x + (n * Δ) * correlator G Δ i l A u x =
      fderiv ℝ (fun v => correlator G Δ i l A v x) u u +
        (3 + Δ) * correlator G Δ i l A u x := by
  have hleft := scaling_derivative (correlator_left hg hx hu hr i l A)
  have hright := scaling_derivative (correlator_right hg hx hu hr i l A)
  have hweight := (scaling_weight (3 + Δ - n * Δ)).fun_mul hleft
  have hball : ∀ᶠ t : ℝ in 𝓝 1, t * radius u < 1 :=
    (tendsto_id.mul_const _).eventually_lt_const (by simpa using hr : (1 : ℝ) * radius u < 1)
  have hlocal : ∀ᶠ t : ℝ in 𝓝 1, correlator G Δ i l A u (t • x) =
      t ^ (3 + Δ - n * Δ) * correlator G Δ i l A (t • u) x := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1), hball] with t ht ht'
    simpa only [Motion.frame_one, transpose_one, one_mul, mul_one, one_mulVec] using
      Motion.correlator_frame hg hx ht (Q := 1) (by simp) hu ht' i l A
  have he := hright.unique (hweight.congr_of_eventuallyEq hlocal)
  simp only [one_smul, Real.one_rpow, one_mul] at he
  linarith only [he]

theorem dilation_magnet_derivative (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (a : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ (fun v => magnet G Δ i l v z) 0 (axis a)) x x +
        (n * Δ) * fderiv ℝ (fun v => magnet G Δ i l v x) 0 (axis a) =
      (1 + Δ) * fderiv ℝ (fun v => magnet G Δ i l v x) 0 (axis a) := by
  let g := fun z => fderiv ℝ (fun v => magnet G Δ i l v z) 0 (axis a)
  have hg' : DifferentiableAt ℝ g x :=
    (magnet_derivative_smooth hg hx i l (axis a)).differentiableAt (by simp)
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 1
  have hlocal : ∀ᶠ t : ℝ in 𝓝 1, g (t • x) = t ^ (Δ - n * Δ) * (t * g x) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1),
      ht.eventually hx.eventually] with t hp htx
    have hf : Good (Motion.frame t 1 x) := by rwa [Motion.frame_one]
    simpa only [g, Motion.frame_one, transpose_one, one_mulVec, map_smul, smul_eq_mul] using
      Motion.magnet_derivative_frame hg hx hf hp (by simp) i l (axis a)
  have hw := (scaling_weight (Δ - n * Δ)).fun_mul ((hasDerivAt_id' (1 : ℝ)).mul_const (g x))
  have he := (scaling_derivative hg').unique (hw.congr_of_eventuallyEq hlocal)
  simp only [one_mul, Real.one_rpow] at he
  change fderiv ℝ g x x + n * Δ * g x = (1 + Δ) * g x
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
