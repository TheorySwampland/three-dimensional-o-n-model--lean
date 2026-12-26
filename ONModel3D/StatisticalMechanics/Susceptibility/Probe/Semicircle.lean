module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Quotient

/-! The finite-graph semicircle estimate with positive vertical endpoint,
as in semicircle.md (5). Only the horizontal coordinate of the response is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open Plane Arc

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

theorem semicircle (p : V → ℝ) {q : V → ℝ} (hq : ∀ y, 0 < q y) (x : V) :
    read A (fun y => p y * q y) q x A.i ^ 2 ≤
      read A (fun y => p y * q y) q x A.j * ∑ y, q y * (1 + p y ^ 2) * A.K x y := by
  let f (t : ℝ) (y : V) := horizontal (p y) (q y) t
  let g (t : ℝ) (y : V) := vertical (p y) (q y) t
  let a (t : ℝ) (y : V) := tangent (p y) (q y) t
  let b (t : ℝ) (y : V) := normal (p y) (q y) t
  have df (t : ℝ) (y : V) : HasDerivAt (fun s => f s y) (a t y) t := deriv_horizontal _ _ _
  have dg (t : ℝ) (y : V) : HasDerivAt (fun s => g s y) (b t y) t := deriv_vertical _ _ _
  have ca (y : V) : Continuous (fun t => a t y) := continuous_tangent _ _
  have cb (y : V) : Continuous (fun t => b t y) := continuous_normal _ _
  let X (t : ℝ) := read A (f t) (g t) x A.i
  let Y (t : ℝ) := read A (f t) (g t) x A.j
  let u (t : ℝ) := ∑ y, amplitude (p y) (q y) t * kernel A (f t) (g t) x y
  let v (t : ℝ) := ∑ y, p y * amplitude (p y) (q y) t * kernel A (f t) (g t) x y
  have hu (t : ℝ) : 0 < u t := Finset.sum_pos'
    (fun y _ => mul_nonneg (amplitude_pos _ (hq y) _).le (Plane.nonneg A _ _ _ _))
    ⟨x, Finset.mem_univ _, mul_pos (amplitude_pos _ (hq x) _) (diag_pos A _ _ x)⟩
  have cu : Continuous u := continuous_finsetSum _ fun y _ =>
    (continuous_amplitude _ _).mul (continuous_kernel A df dg ca cb x y)
  have cv : Continuous v := continuous_finsetSum _ fun y _ =>
    ((continuous_amplitude _ _).const_mul _).mul (continuous_kernel A df dg ca cb x y)
  have hx (t : ℝ) : X t = t^2 * v t := by
    simp only [X, ward_i, f, horizontal, v, Finset.mul_sum, mul_assoc]
  have hy (t : ℝ) : Y t = t * u t := by
    simp only [Y, ward_j, g, vertical, u, Finset.mul_sum, mul_assoc]
  have he : X 1 ^ 2 ≤ Y 1 * u 0 := by
    refine endpoint hu cu cv hx hy ?_
    intro t ht
    have hg (y : V) : 0 ≤ g t y := (mul_pos ht (amplitude_pos _ (hq y) _)).le
    exact ⟨_, _, deriv_read A df dg ca cb x A.i t, deriv_read A df dg ca cb x A.j t,
      velocity A hg (fun y => (speed (p y) (q y) t).le) x (X t) (Y t)⟩
  have f0 : f 0 = 0 := by funext y; simp [f, horizontal]
  have g0 : g 0 = 0 := by funext y; simp [g, vertical]
  have f1 : f 1 = fun y => p y * q y := funext fun y => horizontal_one _ _
  have g1 : g 1 = q := funext fun y => vertical_one _ _
  simpa only [X, Y, u, f0, g0, f1, g1, amplitude_zero, kernel_zero, Frame.K] using he

theorem semicircle_field (f : V → ℝ) {w : V → ℝ} (hw : ∀ y, 0 < w y)
    {t : ℝ} (ht : 0 < t) (x : V) :
    read A f (t • w) x A.i ^ 2 ≤
      (∑ y, w y * kernel A f (t • w) x y) *
      (∑ y, (t^2 * w y + f y ^ 2 / w y) * A.K x y) := by
  let q := t • w
  let p (y : V) := f y / q y
  have hq (y : V) : 0 < q y := mul_pos ht (hw y)
  have hp : (fun y => p y * q y) = f := funext fun y => div_mul_cancel₀ _ (hq y).ne'
  have h := semicircle A p hq x
  rw [hp, ward_j] at h
  refine h.trans_eq ?_
  have he : (∑ y, q y * kernel A f q x y) = t * ∑ y, w y * kernel A f q x y := by
    simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [he, mul_comm t, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [← mul_assoc]
  unfold p q
  rw [Pi.smul_apply, smul_eq_mul]
  have := hw y
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
