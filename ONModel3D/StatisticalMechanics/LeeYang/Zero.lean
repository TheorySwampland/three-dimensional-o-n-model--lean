module

public import ONModel3D.StatisticalMechanics.LeeYang.Admits
public import ONModel3D.StatisticalMechanics.LeeYang.Tube
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! A partition function with stable approximants has no zeros on the tube
over the open cone. The first step starts at a real point, where the
integral is positive, and the second one restores the real axial source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial MeasureTheory Metric
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {u v : Axis I N → ℝ}
  {H : (I → Spin N) → ℝ}

theorem isOpen_shifted_future (hv : v none = 0) (hu : u none = 0) :
    IsOpen {t : ℂ | v + t.im • u ∈ future I a} := by
  have he : {t : ℂ | v + t.im • u ∈ future I a} = ⋂ i : I,
      {t : ℂ | 0 < (v + t.im • u) (some (i,a)) ∧
        (∑ j ∈ Finset.univ.erase a, ((v + t.im • u) (some (i,j)))^2) <
          ((v + t.im • u) (some (i,a)))^2} := by
    ext t
    simp [future, hv, hu]
  have hc (p : Axis I N) : Continuous fun t : ℂ => (v + t.im • u) p :=
    continuous_const.add (Complex.continuous_im.mul continuous_const)
  rw [he]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hc _)).inter
    (isOpen_lt (continuous_finsetSum _ fun j _ => (hc _).pow 2) ((hc _).pow 2))

/-- Nonvanishing with a source `u + i v`, where `v` lies in the open cone. -/
theorem Admits.ne_zero (h : Admits a H) (hv : v ∈ future I a) (hu : u none = 0) :
    (∫ σ, Complex.exp (signal a u σ + Complex.I * signal a v σ + (H σ : ℂ)) ∂prior I N) ≠ 0 := by
  obtain ⟨hc, x, P, M, r, _, hp, hm⟩ := h
  let W (σ : I → Spin N) : ℂ := (Real.exp (H σ + r) : ℂ)
  have h0 : (∫ σ, W σ ∂prior I N) ≠ 0 := by
    have hpos := partition_pos (H := fun σ => H σ + r) (hc.add continuous_const)
    rw [show (∫ σ, W σ ∂prior I N) = ((∫ σ, Real.exp (H σ + r) ∂prior I N : ℝ) : ℂ) from
      integral_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have h1 : (∫ σ, Complex.exp (Complex.I * signal a v σ) * W σ ∂prior I N) ≠ 0 := by
    refine limit_ne_zero (U := {t : ℂ | 0 < t.im})
      (F := fun m t => complexEval (along (fun i => (x i : ℂ)) v t) (P m))
      (f := fun t => ∫ σ, Complex.exp (t * signal a v σ) * W σ ∂prior I N)
      (isOpen_lt continuous_const Complex.continuous_im) (fun m => differentiable_along _ _ _)
      (fun _ hr => hm.uniform hv.1 hr) ?_ (w := 0) (by simpa using h0) (z := Complex.I) (by simp)
    filter_upwards [eventually_gt_atTop 0] with m hm' t ht
    refine nonzero_tube (hp m hm').1 ((hp m hm').2 _ (future_smul hv ht)) _ fun i => ?_
    simp [along]
  have h2 : (∫ σ, Complex.exp (1 * signal a u σ) *
      (Complex.exp (Complex.I * signal a v σ) * W σ) ∂prior I N) ≠ 0 := by
    refine limit_ne_zero (U := {t : ℂ | v + t.im • u ∈ future I a})
      (F := fun m t => complexEval (along (along (fun i => (x i : ℂ)) v Complex.I) u t) (P m))
      (f := fun t => ∫ σ, Complex.exp (t * signal a u σ) *
        (Complex.exp (Complex.I * signal a v σ) * W σ) ∂prior I N)
      (isOpen_shifted_future hv.1 hu) (fun m => differentiable_along _ _ _)
      (fun _ hr => hm.uniform_complex hv.1 hu hr) ?_ (w := 0) (by simpa using h1) (z := 1)
      (by simpa using hv)
    filter_upwards [eventually_gt_atTop 0] with m hm' t ht
    refine nonzero_tube (hp m hm').1 ((hp m hm').2 _ ht) _ fun i => ?_
    simp [along]
  intro hz
  apply h2
  have he (σ : I → Spin N) : Complex.exp (1 * signal a u σ) *
      (Complex.exp (Complex.I * signal a v σ) * W σ) =
        Complex.exp (signal a u σ + Complex.I * signal a v σ + (H σ : ℂ)) * Complex.exp r := by
    simp only [W, Complex.ofReal_exp, Complex.ofReal_add, ← Complex.exp_add]
    congr 1
    ring
  simp only [he, integral_mul_const, hz, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
