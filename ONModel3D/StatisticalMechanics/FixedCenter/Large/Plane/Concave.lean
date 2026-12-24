module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Evolution
public import ONModel3D.StatisticalMechanics.LeeYang.Pair

/-! Log-concavity of the wave approximants in every real combination of the
null directions of one charge. A common rotation moves a point off the real
line into the tube of future directions, so the restriction to the line has
only real zeros, longitudinal-zero/balance.md, lines 27–39. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MvPolynomial LeeYang Filter
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {d : ℕ}
  {P : MvPolynomial (Axis I N) ℝ} {x : Axis I N → ℝ}

/-- The real direction of the charge `X - iZ` with signed site weights. -/
def null (a j : Fin N) (v : I → ℝ) : Axis I N → ℝ := beam v j + beam v a

omit [Fintype I] in
theorem nonzero_line (haj : a ≠ j) (hP : P.IsHomogeneous d)
    (hh : ∀ e ∈ future I a, P.HyperbolicAt e) (hi : Invariant a j P)
    (hx : ∀ i, |x (some (i,a))| < x (some (i,j))) (v : I → ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    eval₂ Complex.ofRealHom (fun k => (x k : ℂ) + ζ * (null a j v k : ℂ)) P ≠ 0 := by
  let z (k : Axis I N) : ℂ := (x k : ℂ) + ζ * (null a j v k : ℂ)
  let w : ℂ := ⟨-ζ.re, ζ.im⟩
  have hw : w ≠ 0 := fun h => hζ.ne' (congrArg Complex.im h)
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let φ := Complex.arg w
  have hc : Real.cos φ = -ζ.re / ‖w‖ := Complex.cos_arg hw
  have hs : Real.sin φ = ζ.im / ‖w‖ := Complex.sin_arg w
  have hpos : 0 < Real.sin φ := hs ▸ div_pos hζ hn
  have hz : ζ.re * Real.sin φ + ζ.im * Real.cos φ = 0 := by
    rw [hs, hc]
    ring
  let y := turn a j (Complex.cosh (φ * Complex.I)) (Complex.sinh (φ * Complex.I)) z
  have hna (i : I) : null a j v (some (i,a)) = v i := by simp [null, beam_some, haj]
  have hnj (i : I) : null a j v (some (i,j)) = v i := by simp [null, beam_some, haj.symm]
  have hch : Complex.cosh (φ * Complex.I) = (Real.cos φ : ℂ) := by
    rw [Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsh : Complex.sinh (φ * Complex.I) = (Real.sin φ : ℂ) * Complex.I := by
    rw [Complex.sinh_mul_I, Complex.ofReal_sin]
  have hya (i : I) : (y (some (i,a))).im = Real.sin φ * x (some (i,j)) := by
    simp only [y, turn, ite_true, hch, hsh, z, hna, hnj]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination v i * hz
  have hyj (i : I) : (y (some (i,j))).im = Real.sin φ * x (some (i,a)) := by
    simp only [y, turn, ite_true, ite_eq_right haj.symm, hch, hsh, z, hna, hnj]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination v i * hz
  have hyk (i : I) (k : Fin N) (ha : k ≠ a) (hj : k ≠ j) : (y (some (i,k))).im = 0 := by
    simp [y, turn, z, ha, hj, null, beam_some]
  have he : (fun k => (y k).im) ∈ future I a := by
    refine ⟨by simp [y, turn, z, null], fun i => ?_⟩
    have hxj := (abs_nonneg _).trans_lt (hx i)
    refine ⟨(mul_pos hpos hxj).trans_eq (hya i).symm, ?_⟩
    have hj : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haj.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ hj, Finset.sum_eq_zero, zero_add]
    dsimp only
    rw [hya, hyj, mul_pow, mul_pow]
    · exact mul_lt_mul_of_pos_left (sq_lt_sq.mpr ((hx i).trans_le (le_abs_self _)))
        (sq_pos_of_pos hpos)
    · intro k hk
      have h := Finset.mem_erase.mp hk
      dsimp only
      rw [hyk i k (Finset.mem_erase.mp h.2).1 h.1, zero_pow two_ne_zero]
  have h := nonzero_tube hP (hh _ he) y (fun _ => rfl)
  rwa [hi.complex] at h

/-- The second logarithmic derivative along a null direction, multiplied by
the square of the value. -/
theorem null_concave (haj : a ≠ j) (hP : P.IsHomogeneous d)
    (hh : ∀ e ∈ future I a, P.HyperbolicAt e) (hi : Invariant a j P)
    (hx : ∀ i, |x (some (i,a))| ≤ x (some (i,j))) (v : I → ℝ) :
    eval x (dir (null a j v) (dir (null a j v) P)) * eval x P ≤
      eval x (dir (null a j v) P) * eval x (dir (null a j v) P) := by
  have hs (y : Axis I N → ℝ) (hy : ∀ i, |y (some (i,a))| < y (some (i,j))) :
      eval y (dir (null a j v) (dir (null a j v) P)) * eval y P ≤
        eval y (dir (null a j v) P) * eval y (dir (null a j v) P) := by
    by_cases h0 : eval y P = 0
    · rw [h0, mul_zero]
      exact mul_self_nonneg _
    let w := null a j v
    let Q (t : ℂ) := complexLine P (fun k => (y k : ℂ) + t * (w k : ℂ)) w
    refine rayleigh Q ?_ ?_ ?_ ?_ ?_ h0
    · intro s t hs ht
      unfold Q
      rw [eval_complexLine]
      have h := nonzero_line haj hP hh hi hy v (ζ := t+s) (by simpa using add_pos ht hs)
      simpa only [add_mul, add_assoc] using h
    · simpa only [Q, eval_complexLine, zero_mul, add_zero] using hasDerivAt_eval₂ P y w
    · simpa only [Q, derivative_complexLine, eval_complexLine, zero_mul, add_zero] using
        hasDerivAt_eval₂ (dir w P) y w
    · simp only [Q, eval_complexLine, zero_mul, add_zero, eval₂_ofReal]
    · simp only [Q, derivative_complexLine, eval_complexLine, zero_mul, add_zero, eval₂_ofReal]
      rfl
  let y (δ : ℝ) := x + δ • beam (fun _ => 1) j
  have hy : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have ht (Q : MvPolynomial (Axis I N) ℝ) :
      Tendsto (fun δ => eval (y δ) Q) (𝓝[>] (0:ℝ)) (𝓝 (eval x Q)) := by
    have h := ((Q.continuous_eval.comp hy).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa [y, Function.comp_def] using h
  refine le_of_tendsto_of_tendsto ((ht _).mul (ht _)) ((ht _).mul (ht _)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine hs (y δ) fun i => ?_
  have hδ' : 0 < δ := hδ
  simp only [y, Pi.add_apply, Pi.smul_apply, beam_some, ite_true, ite_eq_right haj, smul_eq_mul,
    mul_zero, add_zero, mul_one]
  exact (hx i).trans_lt (lt_add_of_pos_right _ hδ')

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
