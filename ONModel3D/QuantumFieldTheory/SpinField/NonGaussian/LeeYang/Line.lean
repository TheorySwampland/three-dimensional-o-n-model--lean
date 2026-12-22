module

public import ONModel3D.StatisticalMechanics.LeeYang.Admits
import ONModel3D.StatisticalMechanics.LeeYang.Closed

/-!
# Lines in the closed Lee–Yang cone

A profile may vanish on part or all of the finite graph. At each fixed
polynomial degree one can take a limit of strictly positive profiles.
Directional derivatives then give its individual Fourier coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Filter MeasureTheory MvPolynomial StatisticalMechanics.LeeYang
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {x v : Axis I N → ℝ}
  {P : ℕ → MvPolynomial (Axis I N) ℝ} {M : ℝ} {f : I → ℝ}

/-- Real-rootedness includes profiles on the boundary of the cone. -/
theorem splits_beam (hs : Stable a P) (hf : ∀ i, 0 ≤ f i)
    (x : Axis I N → ℝ) {m : ℕ} (hm : 0 < m) :
    (affineLineRestriction x (beam f a) (P m)).Splits := by
  let w := beam (fun _ : I => 1) a
  have hw : w ∈ future I a := future_beam a (fun _ => zero_lt_one)
  have hv : beam f a ∈ causal I a := by
    refine ⟨rfl,fun i => ?_⟩
    have hz : ∑ j ∈ Finset.univ.erase a, beam f a (some (i,j)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [beam_some, (Finset.mem_erase.mp hj).1]
    rw [hz, beam_some, ite_eq_left rfl]
    exact ⟨hf i,sq_nonneg _⟩
  obtain ⟨hd,hp⟩ := hs m hm
  refine splits_of_tendsto (l := 𝓝[>] (0:ℝ)) (d := level I m)
    (P := fun t => affineLineRestriction x (beam f a + t • w) (P m))
    (.of_forall fun _ => hd.natDegree_affineLineRestriction_le _ _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hp _ (causal_add_future hv (future_smul hw ht))).2 x
  intro t
  have hc : Continuous (fun s : ℝ => eval (x + t • (beam f a + s • w)) (P m)) :=
    (P m).continuous_eval.comp (show Continuous (fun s : ℝ => x + t • (beam f a + s • w))
      from by fun_prop)
  simp only [line_eval]
  simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem coeff_line (p : MvPolynomial (Axis I N) ℝ) (x v : Axis I N → ℝ) (n : ℕ) :
    (n.factorial : ℝ) * (affineLineRestriction x v p).coeff n =
      eval x ((dir v)^[n] p) := by
  have he : Polynomial.derivative^[n] (affineLineRestriction x v p) =
      affineLineRestriction x v ((dir v)^[n] p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_line,
        Function.iterate_succ_apply']
  have h := Polynomial.coeff_iterate_derivative (k := n) (affineLineRestriction x v p) 0
  rw [he, Polynomial.coeff_zero_eq_eval_zero, line_zero, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul] at h
  exact h.symm

private theorem reads_power {W : (I → Spin N) → ℂ}
    (hr : Reads a x P W M) (hv : v none = 0) (n : ℕ) :
    ∃ B : ℝ, Reads a x (fun m => (dir v)^[n] (P m))
      (fun σ => signal a v σ ^ n * W σ) B := by
  induction n with
  | zero => exact ⟨M, by simpa using hr⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨_,by simpa only [Function.iterate_succ_apply', pow_succ', mul_assoc] using
      hB.differentiate hv⟩

/-- All orders are read along one sequence of approximants. -/
theorem tendsto_line {H : (I → Spin N) → ℝ}
    (hr : Reads a x P (fun σ => (Real.exp (H σ) : ℂ)) M) (f : I → ℝ) (n : ℕ) :
    Tendsto (fun m => (eval x ((dir (beam f a))^[n] (P m)) : ℂ)) atTop
      (𝓝 ((-Complex.I)^n *
        ((∫ σ, projection f a σ ^ n * Real.exp (H σ) ∂prior I N : ℝ) : ℂ))) := by
  obtain ⟨_,h⟩ := reads_power hr (beam_none f a) n
  have ht := h.tendsto
  simp only [signal_projection, phase, ite_true, mul_pow, mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_const_mul, integral_complex_ofReal] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
