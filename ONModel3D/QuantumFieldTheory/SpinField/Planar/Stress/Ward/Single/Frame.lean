module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Linear

/-! Similarities of one stress with one marked magnetic point. These
differential formulas use only smoothness, linearity and primary covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry Matrix ScalarStressKernel Motion
open Insertion.Radial (Good)

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2} {Q : Tensor} {t : ℝ}

private theorem change_frame (hp : G.IsPrimary (fun _ => Δ)) (hx : Good x)
    (ht : 0 < t) (hQ : Q.transpose * Q = 1) (hu : u ≠ 0) (hr : t * radius u < 1)
    (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l A u (frame t Q x) =
      t ^ (3 + Δ - n * Δ) * correlator G Δ i l (Q.transpose * A * Q)
        (t • Q.transpose.mulVec u) x := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hru : radius (t • Q.transpose.mulVec u) < 1 := by
    rw [radius_smul ht.le, radius_mulVec (by rw [transpose_transpose, hQ'])]
    exact hr
  have hu' : t • Q.transpose.mulVec u ≠ 0 := by
    refine smul_ne_zero ht.ne' fun he => hu ?_
    rw [← one_mulVec u, ← hQ', ← mulVec_mulVec, he, mulVec_zero]
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  let R (D : Tensor) : Fin (n + 2) → Fin 2 ⊕ Tensor := Fin.cons (.inr D) L
  have he := (hp _ (R (Q.transpose * A * Q)) _
    (correlator_distinct hx hu' hru)).1 Q 0 _ hQ (inv_pos.mpr ht)
  have hl : transform Q ∘ R (Q.transpose * A * Q) = R A := by
    unfold R L
    rw [Fin.comp_cons, Fin.comp_cons]
    simp only [transform, ← Matrix.mul_assoc, hQ', one_mul, Matrix.mul_assoc A Q Q.transpose,
      mul_one]
    rfl
  have hd : (∑ j, dimension (fun _ => Δ) (R (Q.transpose * A * Q) j)) =
      (3 + Δ) + n * Δ := by
    simp [R, L, Fin.sum_univ_succ, dimension]
    ring
  rw [hl, hd] at he
  unfold correlator
  rw [← frame_two ht hQ, factor_frame ht hQ, ← scale_cancel ht]
  exact congrArg (_ * ·) he

private theorem interior_derivative (hs : Conservation.Smooth G) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    DifferentiableAt ℝ (fun v => correlator G Δ i l A v x) u := by
  have hf : ContDiffAt ℝ ∞ (fun v => (v, x)) u := contDiffAt_id.prodMk contDiffAt_const
  exact ((correlator_smooth_of_smooth (Δ := Δ) hs hx hu hr i l A).comp (f := fun v => (v, x)) u hf).differentiableAt
    (by simp)

private theorem exterior_derivative (hs : Conservation.Smooth G) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    DifferentiableAt ℝ (correlator G Δ i l A u) x := by
  have hf : ContDiffAt ℝ ∞ (fun z => (u, z)) x := contDiffAt_const.prodMk contDiffAt_id
  exact ((correlator_smooth_of_smooth (Δ := Δ) hs hx hu hr i l A).comp (f := fun z => (u, z)) x hf).differentiableAt
    (by simp)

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

theorem dilation_correlator (hp : G.IsPrimary (fun _ => Δ)) (hs : Conservation.Smooth G) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    fderiv ℝ (correlator G Δ i l A u) x x + (n * Δ) * correlator G Δ i l A u x =
      fderiv ℝ (fun v => correlator G Δ i l A v x) u u +
        (3 + Δ) * correlator G Δ i l A u x := by
  have hleft := scaling_derivative (interior_derivative (Δ := Δ) hs hx hu hr i l A)
  have hright := scaling_derivative (exterior_derivative (Δ := Δ) hs hx hu hr i l A)
  have hweight := (scaling_weight (3 + Δ - n * Δ)).fun_mul hleft
  have hball : ∀ᶠ t : ℝ in 𝓝 1, t * radius u < 1 :=
    (tendsto_id.mul_const _).eventually_lt_const (by simpa using hr : (1 : ℝ) * radius u < 1)
  have hlocal : ∀ᶠ t : ℝ in 𝓝 1, correlator G Δ i l A u (t • x) =
      t ^ (3 + Δ - n * Δ) * correlator G Δ i l A (t • u) x := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1), hball] with t ht ht'
    simpa only [Motion.frame_one, transpose_one, one_mul, mul_one, one_mulVec] using
      change_frame hp hx ht (Q := 1) (by simp) hu ht' i l A
  have he := hright.unique (hweight.congr_of_eventuallyEq hlocal)
  simp only [one_smul, Real.one_rpow, one_mul] at he
  linarith only [he]

private theorem varying (hs : Conservation.Smooth G) (ht : G.IsConservedTraceless)
    (hx : Good x) (i : Fin 2) (l : Fin n → Fin 2) {f : ℝ → Tensor} {A : Tensor}
    {p : ℝ → Point 2} (ha : HasDerivAt f A 0) (hp : HasDerivAt p u 0)
    (hu : p 0 ≠ 0) (hr : radius (p 0) < 1) :
    HasDerivAt (fun r => correlator G Δ i l (f r) (p r) x)
      (fderiv ℝ (fun v => correlator G Δ i l (f 0) v x) (p 0) u +
        correlator G Δ i l A (p 0) x) 0 := by
  refine Chart.moving (f := fun r D => correlator G Δ i l D (p r) x)
    (g := fun D => fderiv ℝ (fun v => correlator G Δ i l D v x) (p 0) u) ?_ ?_ ?_
  · filter_upwards [hp.continuousAt.tendsto.eventually_ne hu,
      ((continuous_radius.tendsto _).comp hp.continuousAt.tendsto).eventually_lt_const hr]
      with r hn hr'
    exact correlator_linear_of_stress ht hx hn hr' i l
  · exact fun D => (interior_derivative (Δ := Δ) hs hx hu hr i l D).hasFDerivAt.comp_hasDerivAt 0 hp
  · intro a b
    exact open scoped Matrix.Norms.Operator in
      (entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) ha

private theorem moving_word {F : Config 2 n → ℝ} (hf : DifferentiableAt ℝ F x)
    (b c : Fin 3) :
    HasDerivAt (fun r => F (frame 1 (turn b c r) x))
      (fderiv ℝ F x (Insertion.Radial.angular x b c)) 0 := by
  have hd : HasFDerivAt F (fderiv ℝ F x) (frame 1 (turn b c 0) x) := by
    simpa only [turn_zero, frame_one, one_smul] using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 (turn_deriv_frame b c x)

/-- The infinitesimal rotation of the spatial polarization at the
interior stress insertion. -/
theorem rotation_correlator (hP : G.IsPrimary (fun _ => Δ)) (hs : Conservation.Smooth G)
    (ht : G.IsConservedTraceless) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (b c : Fin 3) :
    fderiv ℝ (correlator G Δ i l A u) x (Insertion.Radial.angular x b c) =
      -fderiv ℝ (fun v => correlator G Δ i l A v x) u ((J b c).mulVec u) +
        correlator G Δ i l (A * J b c - J b c * A) u x := by
  have hd := moving_word (exterior_derivative (Δ := Δ) hs hx hu hr i l A) b c
  have hp := inverse_turn_deriv_point b c u
  have he := varying (Δ := Δ) hs ht hx i l (turn_deriv_polarization b c A) hp
    (by simpa using hu) (by simpa using hr)
  simp only [turn_zero, transpose_one, one_mul, mul_one, one_mulVec, map_neg] at he
  refine hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  simpa only [Real.one_rpow, one_mul, one_smul] using
    change_frame hP hx one_pos (turn_orthogonal b c r) hu (by simpa using hr) i l A

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
