module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction

/-! A transverse section of the diagonal difference of the three-point
kernel. The radial factor on this section has a positive second derivative.
This gives a fixed detector point without an asymptotic estimate at a pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Filter QFTInfra.Foundation QFTInfra.CFT Geometry
open scoped Topology ContDiff

/-- The fifth inverse power of a distance in the squared radial variable. -/
def fifth (w : ℝ) : ℝ := w ^ (-(5 : ℝ) / 2)

theorem fifth_sqrt {w : ℝ} (hw : 0 < w) :
    fifth w = (Real.sqrt w ^ 5)⁻¹ := by
  rw [fifth, neg_div, Real.rpow_neg hw.le, Real.sqrt_eq_rpow,
    show (5 : ℝ) / 2 = 1 / 2 * (5 : ℕ) by norm_num, Real.rpow_mul hw.le,
    Real.rpow_natCast]

private theorem fifth_first {w : ℝ} (hw : 0 < w) :
    HasDerivAt fifth ((-5 / 2) * w ^ (-(7 : ℝ) / 2)) w := by
  simpa only [fifth, id_eq, one_mul, show -(5 : ℝ) / 2 - 1 = -7 / 2 by norm_num] using!
    (hasDerivAt_id' w).rpow_const (p := -5 / 2) (Or.inl hw.ne')

private theorem fifth_second {w : ℝ} (hw : 0 < w) :
    HasDerivAt (deriv fifth) ((35 / 4) * w ^ (-(9 : ℝ) / 2)) w := by
  have h := ((hasDerivAt_id' w).rpow_const (p := -7 / 2) (Or.inl hw.ne')).const_mul
    (-5 / 2 : ℝ)
  simp only [one_mul, show -(7 : ℝ) / 2 - 1 = -9 / 2 by norm_num, ← mul_assoc] at h
  rw [show -(5 : ℝ) / 2 * (-7 / 2) = 35 / 4 by norm_num] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with t ht using (fifth_first ht).deriv

/-- Product of the radial factors at the ends of a unit segment. -/
def profile (w : ℝ) : ℝ := fifth w * fifth (w + 1)

theorem profile_first {w : ℝ} (hw : 0 < w) :
    HasDerivAt profile (deriv fifth w * fifth (w + 1) + fifth w * deriv fifth (w + 1)) w := by
  have hw' : 0 < w + 1 := by positivity
  have h1 := (fifth_first hw).differentiableAt.hasDerivAt
  have h2 := (fifth_first hw').differentiableAt.hasDerivAt
  simpa only [profile, Function.comp_def, mul_one] using!
    h1.fun_mul (h2.comp w ((hasDerivAt_id' w).add_const 1))

theorem profile_convex {w : ℝ} (hw : 0 < w) :
    ∃ r : ℝ, 0 < r ∧ HasDerivAt (deriv profile) r w := by
  have hw' : 0 < w + 1 := by positivity
  have hs := (hasDerivAt_id' w).add_const 1
  have ht := ((fifth_second hw).fun_mul ((fifth_first hw').comp w hs)).fun_add
    ((fifth_first hw).fun_mul ((fifth_second hw').comp w hs))
  have he : deriv profile =ᶠ[𝓝 w] fun t =>
      deriv fifth t * fifth (t + 1) + fifth t * deriv fifth (t + 1) := by
    filter_upwards [lt_mem_nhds hw] with t ht' using (profile_first ht').deriv
  refine ⟨_, ?_, ht.congr_of_eventuallyEq he⟩
  simp only [Function.comp_apply, (fifth_first hw).deriv, (fifth_first hw').deriv, mul_one]
  have hn {t : ℝ} (h : 0 < t) : (-5 / 2) * t ^ (-(7 : ℝ) / 2) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos h _)
  have hpos {t : ℝ} (h : 0 < t) : 0 < fifth t := Real.rpow_pos_of_pos h _
  exact add_pos (add_pos (mul_pos (by positivity) (hpos hw'))
    (mul_pos_of_neg_of_neg (hn hw) (hn hw')))
    (add_pos (mul_pos_of_neg_of_neg (hn hw) (hn hw')) (mul_pos (hpos hw) (by positivity)))

/-- Diagonal response on the plane through the first point, transverse to
the line connecting the two probes. -/
def transverse (Δ s t : ℝ) : ℝ :=
  -(3 * Δ) / (8 * Real.pi) * ((s ^ 2 - t ^ 2) * profile (s ^ 2 + t ^ 2))

private theorem transverse_first (Δ s t : ℝ) (hw : 0 < s ^ 2 + t ^ 2) :
    deriv (fun r => transverse Δ r t) s =
      -(3 * Δ) / (8 * Real.pi) *
        (2 * s * profile (s ^ 2 + t ^ 2) +
          (s ^ 2 - t ^ 2) * (deriv profile (s ^ 2 + t ^ 2) * (2 * s))) := by
  have h := (hasDerivAt_id' s).fun_pow 2
  have hp := (profile_first hw).differentiableAt.hasDerivAt
  have hd := ((h.sub_const (t ^ 2)).fun_mul
    (hp.comp s (h.add_const (t ^ 2)))).const_mul (-(3 * Δ) / (8 * Real.pi))
  simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! hd.deriv

/-- Evaluating at (3, 4) fixes the sign. All terms containing the first
radial derivative cancel in the mixed derivative. -/
theorem transverse_mixed_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < deriv (fun t : ℝ => deriv (fun s => transverse Δ s t) 3) 4 := by
  let s : ℝ := 3
  let t : ℝ := 4
  have hw : 0 < s ^ 2 + t ^ 2 := by norm_num [s, t]
  obtain ⟨r, hr, hr'⟩ := profile_convex hw
  have h := (hasDerivAt_id' t).fun_pow 2
  have hq := h.const_add (s ^ 2)
  have hp := (profile_first hw).differentiableAt.hasDerivAt
  have hd := (((hp.comp t hq).const_mul (2 * s)).fun_add
    ((h.const_sub (s ^ 2)).fun_mul ((hr'.comp t hq).mul_const (2 * s)))).const_mul
    (-(3 * Δ) / (8 * Real.pi))
  have he : (fun y : ℝ => deriv (fun x => transverse Δ x y) s) =ᶠ[𝓝 t]
      fun y => -(3 * Δ) / (8 * Real.pi) *
        (2 * s * profile (s ^ 2 + y ^ 2) +
          (s ^ 2 - y ^ 2) * (deriv profile (s ^ 2 + y ^ 2) * (2 * s))) := by
    exact Eventually.of_forall fun y => transverse_first Δ s y
      (add_pos_of_pos_of_nonneg (by norm_num [s]) (sq_nonneg _))
  change 0 < deriv (fun y : ℝ => deriv (fun x => transverse Δ x y) s) t
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  convert (show 0 < 126 * Δ * r / Real.pi by positivity) using 1
  dsimp only [s, t]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
