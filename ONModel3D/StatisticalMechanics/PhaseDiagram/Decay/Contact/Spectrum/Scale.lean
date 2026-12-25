module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Turn

/-! Two symmetries of the means in the two sources: the reflection of the second axis
makes them real, and the conservation of the planar charge moves a common factor of
the two sources to one of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_value continuous_labels rotateAll value_rotate labels_rotate)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {p q : I → ℝ} {P M : List (I → ℝ)}

theorem cmean_conj (H : (I → Spin N) → ℝ) (F : (I → Spin N) → ℂ) :
    cmean H (fun σ => conj (F σ)) = conj (cmean H F) := by
  rw [cmean, cmean, map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal]

theorem value_flip (hij : i ≠ j) (f : I → ℝ) (σ : I → Spin N) :
    value i j f (rotateAll (Pairing.flip j) σ) = conj (value i j f σ) := by
  rw [value, value, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hi : (rotateAll (Pairing.flip j) σ x).val i = (σ x).val i := by
    change Pairing.flip j (σ x).val i = _
    rw [Pairing.flip_apply, ite_eq_right hij]
  have hj : (rotateAll (Pairing.flip j) σ x).val j = -(σ x).val j := by
    change Pairing.flip j (σ x).val j = _
    rw [Pairing.flip_apply, ite_eq_left rfl]
  rw [coord, coord, hi, hj]
  simp

/-- The means in the two sources are real. -/
theorem load_real (hij : i ≠ j) (p q : I → ℝ) (P M : List (I → ℝ)) :
    cmean (exchange u v J) (loaded i j p q P M) = (load u v J i j p q P M : ℂ) := by
  have h := cmean_rotate (u := u) (v := v) (J := J) (Pairing.flip j) (continuous_loaded i j p q P M)
  have he : (fun σ : I → Spin N => loaded i j p q P M (rotateAll (Pairing.flip j) σ)) =
      fun σ => conj (loaded i j p q P M σ) := by
    funext σ
    rw [loaded, loaded, map_mul, ← Complex.exp_conj, map_add, value_flip hij, value_flip hij,
      labels, labels, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, value_flip hij]
  rw [he, cmean_conj] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- A common factor of the two sources. -/
theorem load_common (hij : i ≠ j) (p q : I → ℝ) (P : List (I → ℝ)) {y : ℝ} (hy : 0 < y) :
    load u v J i j (y • p) (y • q) P [] = y ^ P.length * load u v J i j (y ^ 2 • p) q P [] := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  let c (θ : ℂ) : ℂ := Complex.exp (θ * Complex.I)
  let A (θ : ℂ) (σ : I → Spin N) : ℂ := c θ ^ P.length * (labels i j P ([] : List (I → ℝ)) σ *
    Complex.exp (c θ * value i j (y • p) σ + c (-θ) * conj (value i j (y • q) σ)))
  have hc : Differentiable ℂ c := by fun_prop
  have hl : Continuous fun x : ℂ × (I → Spin N) => labels i j P ([] : List (I → ℝ)) x.2 :=
    (continuous_labels i j _ _).comp continuous_snd
  have hv (f : I → ℝ) : Continuous fun x : ℂ × (I → Spin N) => value i j f x.2 :=
    (continuous_value i j f).comp continuous_snd
  have h1 : Continuous fun x : ℂ × (I → Spin N) => c x.1 := hc.continuous.comp continuous_fst
  have h2 : Continuous fun x : ℂ × (I → Spin N) => c (-x.1) :=
    hc.continuous.comp continuous_fst.neg
  have h3 : Continuous fun x : ℂ × (I → Spin N) => conj (value i j (y • q) x.2) :=
    Complex.continuous_conj.comp (hv _)
  have hE := Complex.continuous_exp.comp ((h1.mul (hv (y • p))).add (h2.mul h3))
  have hcd (θ : ℂ) : HasDerivAt c (c θ * Complex.I) θ := by
    simpa using ((hasDerivAt_id θ).mul_const Complex.I).cexp
  have hcn (θ : ℂ) : HasDerivAt (fun θ => c (-θ)) (-(c (-θ) * Complex.I)) θ := by
    have h := (hcd (-θ)).comp θ (hasDerivAt_neg θ)
    rw [mul_neg_one] at h
    exact h
  have hd : Differentiable ℂ fun θ => cmean (exchange u v J) (A θ) := by
    intro θ
    refine (hasDerivAt_cmean (𝕜 := ℂ) hH (A := A) (B := fun θ σ =>
      (P.length * c θ ^ (P.length - 1) * (c θ * Complex.I)) * (labels i j P ([] : List (I → ℝ)) σ *
        Complex.exp (c θ * value i j (y • p) σ + c (-θ) * conj (value i j (y • q) σ))) +
      c θ ^ P.length * (labels i j P ([] : List (I → ℝ)) σ *
        (Complex.exp (c θ * value i j (y • p) σ + c (-θ) * conj (value i j (y • q) σ)) *
          (c θ * Complex.I * value i j (y • p) σ +
            -(c (-θ) * Complex.I) * conj (value i j (y • q) σ)))))
      ((h1.pow _).mul (hl.mul hE)) ((((continuous_const.mul (h1.pow _)).mul
        (h1.mul continuous_const)).mul (hl.mul hE)).add ((h1.pow _).mul (hl.mul (hE.mul
          (((h1.mul continuous_const).mul (hv _)).add ((h2.mul continuous_const).neg.mul h3))))))
      (fun θ σ => ?_) θ).differentiableAt
    exact ((hcd θ).pow _).mul ((((hcd θ).mul_const _).add ((hcn θ).mul_const _)).cexp.const_mul _)
  have hreal (θ : ℝ) : cmean (exchange u v J) (A θ) =
      cmean (exchange u v J) (loaded i j (y • p) (y • q) P []) := by
    rw [← cmean_rotate (((plane hij).single i).turn.rotation θ) (continuous_loaded i j _ _ P [])]
    refine congrArg _ (funext fun σ => ?_)
    have hn : c (-θ) = conj (c θ) := by
      simp only [c]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [loaded, labels_rotate, value_rotate, value_rotate, map_mul]
    simp only [A]
    rw [hn, mul_assoc]
    congr 1
    simp only [c, Multiset.coe_card, List.length_nil, Nat.cast_zero, sub_zero, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have h := entire_eq hd (differentiable_const _) hreal (-(Complex.I * Real.log y))
  have hcy : c (-(Complex.I * Real.log y)) = y := by
    simp only [c]
    rw [show -(Complex.I * (Real.log y : ℂ)) * Complex.I = ((Real.log y : ℝ) : ℂ) by
      linear_combination (-(Real.log y : ℂ)) * Complex.I_mul_I, ← Complex.ofReal_exp, Real.exp_log hy]
  have hcy' : c (Complex.I * Real.log y) = (y⁻¹ : ℝ) := by
    simp only [c]
    rw [show (Complex.I * (Real.log y : ℂ)) * Complex.I = ((-Real.log y : ℝ) : ℂ) by
      push_cast
      linear_combination (Real.log y : ℂ) * Complex.I_mul_I, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log hy]
  have hf : A (-(Complex.I * Real.log y)) = fun σ => ((y ^ P.length : ℝ) : ℂ) *
      loaded i j (y ^ 2 • p) q P [] σ := by
    funext σ
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    simp only [A]
    rw [neg_neg, hcy, hcy', loaded, value_smul, value_smul, value_smul, map_mul, Complex.conj_ofReal]
    push_cast
    rw [inv_mul_cancel_left₀ hy0]
    ring_nf
  rw [hf, cmean_const_mul, load_real hij, load_real hij] at h
  exact_mod_cast h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
