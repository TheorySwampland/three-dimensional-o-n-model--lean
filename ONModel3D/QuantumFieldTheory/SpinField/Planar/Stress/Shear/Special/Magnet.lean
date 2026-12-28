module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Transport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Exterior translations of the magnetic first derivative at the
center of the ball. The finite motion has derivative one there and
its weight produces the scalar term. -/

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

theorem radial_at_origin (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (i : Fin 2) (l : Fin n → Fin 2) :
    DifferentiableAt ℝ (fun z => magnet G Δ i l z x) 0 :=
  ((magnet_smooth hc hx i l).comp (0 : Point 2) (f := fun z => (z, x))
    (g := Function.uncurry (magnet G Δ i l)) (by fun_prop)).differentiableAt (by simp)

private theorem radial_gradient (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (v : Point 2) :
    fderiv ℝ (fun z => magnet G Δ i l z x) 0 v =
      fderiv ℝ (Function.uncurry (magnet G Δ i l)) (0, x) (v, 0) := by
  have h := Radial.through ((magnet_smooth hc hx i l).differentiableAt (by simp)) (v, 0)
  refine (Radial.through (radial_at_origin hc hx i l) v).unique ?_
  refine h.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => by simp [Function.uncurry]

theorem magnet_deriv_smooth (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (v : Point 2) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun z => magnet G Δ i l z y) 0 v) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (magnet G Δ i l))) (0, x) :=
    (magnet_smooth hc hx i l).fderiv_right (by simp)
  have hh := hd.comp x (f := fun y => ((0 : Point 2), y))
    ((contDiffAt_const (c := (0 : Point 2))).prodMk contDiffAt_id)
  refine (hh.clm_apply (contDiffAt_const (c := (v, (0 : Config 2 n))))).congr_of_eventuallyEq ?_
  filter_upwards [hx.eventually] with y hy
  exact radial_gradient hc hy i l v

private theorem radial_sq (v : Point 2) :
    HasDerivAt (fun s : ℝ => radius (s • v) ^ 2) 0 0 := by
  have he : (fun s : ℝ => radius (s • v) ^ 2) = fun s : ℝ => s ^ 2 * radius v ^ 2 := by
    funext s
    rw [radius_sq, smul_dotProduct, dotProduct_smul, radius_sq, smul_eq_mul, smul_eq_mul]
    ring
  rw [he]
  exact (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const _).congr_deriv (by norm_num)

theorem den_origin_deriv (j : Fin 3) (t : ℝ) (v : Point 2) :
    HasDerivAt (fun s : ℝ => den j t (s • v)) (-2 * t * v j) 0 := by
  have hp := (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_mul (2 * t)).const_sub 1
  exact (hp.add ((radial_sq v).const_mul (t ^ 2))).congr_deriv (by ring)

theorem move_origin_deriv (j : Fin 3) (t : ℝ) (v : Point 2) :
    HasDerivAt (fun s : ℝ => move j t (s • v)) v 0 := by
  have hp : den j t ((0 : ℝ) • v) ≠ 0 := by simp [den_origin]
  have h := (den_origin_deriv j t v).inv hp
  have he := ((hasDerivAt_id' (0 : ℝ)).smul_const v).sub
    (((radial_sq v).const_mul t).smul_const (axis (d := 2) j))
  refine (h.smul he).congr_deriv ?_
  simp [den_origin, radius]

theorem magnet_origin (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hy : Radial.Good (Radial.step x j t)) (i : Fin 2) (l : Fin n → Fin 2) :
    magnet G Δ i l 0 (Radial.step x j t) = magnet G Δ i l 0 x := by
  have he := magnet_move hc hx hy (u := 0) (by simp [radius]) (by simp [den_origin]) i l
  simpa only [move_origin, den_origin, Real.one_rpow, one_mul] using he.symm

theorem gradient_step (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hy : Radial.Good (Radial.step x j t)) (i : Fin 2) (l : Fin n → Fin 2) (v : Point 2) :
    fderiv ℝ (fun z => magnet G Δ i l z (Radial.step x j t)) 0 v =
      fderiv ℝ (fun z => magnet G Δ i l z x) 0 v +
        t * (2 * Δ * v j * magnet G Δ i l 0 x) := by
  let y := Radial.step x j t
  have h₁ : HasFDerivAt (fun z => magnet G Δ i l z x)
      (fderiv ℝ (fun z => magnet G Δ i l z x) 0) (move j t ((0 : ℝ) • v)) := by
    rw [zero_smul, move_origin]
    exact (radial_at_origin hc hx i l).hasFDerivAt
  have h₂ : HasDerivAt (fun s : ℝ => magnet G Δ i l (s • v) y)
      (fderiv ℝ (fun z => magnet G Δ i l z y) 0 v) 0 := by
    simpa only [zero_add] using Radial.through (radial_at_origin hc hy i l) v

  have h₃ := (den_origin_deriv j t v).rpow_const (p := Δ)
    (Or.inl (by simp [den_origin]))
  have hl := h₁.comp_hasDerivAt 0 (move_origin_deriv j t v)
  have hg := h₃.mul h₂
  have hlim : Tendsto (fun s : ℝ => radius (s • v)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => radius (s • v)) :=
      continuous_radius.comp (continuous_id.smul continuous_const)
    simpa [radius] using h.tendsto 0
  have hd : Tendsto (fun s : ℝ => den j t (s • v)) (𝓝 0) (𝓝 1) := by
    simpa only [zero_smul, den_origin] using (den_origin_deriv j t v).continuousAt.tendsto
  have he := hl.unique (hg.congr_of_eventuallyEq (by
    filter_upwards [hlim.eventually_lt_const zero_lt_one, hd.eventually_const_lt zero_lt_one]
      with s hr hpos
    exact magnet_move hc hx hy hr hpos i l))
  simp only [zero_smul, den_origin, Real.one_rpow, y, magnet_origin hc hx hy, one_mul, mul_one] at he
  linarith only [he]

end Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {x : Config 2 n}

theorem magnet_translation (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (a j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => magnet G Δ i l z y) 0 (axis a))
        x (Radial.translation n j) =
      if a = j then 2 * Δ * magnet G Δ i l 0 x else 0 := by
  let f := fun y => fderiv ℝ (fun z => magnet G Δ i l z y) 0 (axis a)
  have hf : DifferentiableAt ℝ f x :=
    (Chart.magnet_deriv_smooth hc hx i l (axis a)).differentiableAt (by simp)
  have he : HasDerivAt (fun t => f (Radial.step x j t))
      (2 * Δ * (axis (d := 2) a j) * magnet G Δ i l 0 x) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const
      (2 * Δ * (axis (d := 2) a j) * magnet G Δ i l 0 x)).const_add (f x))
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Chart.step_good hx j] with t ht
    exact Chart.gradient_step hc hx ht i l (axis a)
  have h := (Radial.through hf (Radial.translation n j)).unique he
  rw [h]
  by_cases ha : a = j
  · simp [axis, ha]
  · simp [axis, ha, Ne.symm ha]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
