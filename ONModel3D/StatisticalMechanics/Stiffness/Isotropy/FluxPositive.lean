module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Flux

/-! Positivity of the sheared diagonal form on the plane. Translations inside
the plane commute with the exchange of the two axes, so finitely many levels
and plane sites combine into one family of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open scoped ComplexConjugate

variable {K : Fin 3 → Fin 3 → Site → ℝ} {P : Fin 3 → Fin 3 → Momentum → ℂ} {C : ℝ}

theorem measurable_fluxWave (h : RegularTensor K P C) {N : ℕ} (a b : Fin N → ℂ) :
    Measurable (fluxWave P a b) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => measurable_entry h _ _ _ _ _

theorem norm_fluxWave_le (h : RegularTensor K P C) {N : ℕ} (a b : Fin N → ℂ) (k : Momentum) :
    ‖fluxWave P a b k‖ ≤ ∑ i, ∑ j, (‖a i‖ + ‖b i‖) * (‖a j‖ + ‖b j‖) * C :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => entry_norm h _ _ _ _ _ _))

private theorem site_gap (i j : ℤ) (x y : Fin 2 → ℤ) :
    (![j + y 0, y 0, y 1] : Site) - exchange ![i + x 0, x 0, x 1] =
      planeSite (y - x) + ![j, -i, 0] := by
  funext l
  fin_cases l
  · change j + y 0 - x 0 = y 0 - x 0 + j
    ring
  · change y 0 - (i + x 0) = y 0 - x 0 + -i
    ring
  · change y 1 - x 1 = y 1 - x 1 + 0
    ring

theorem flux_positive (h : RegularTensor K P C) (hK : DiagonalPositive K) {N : ℕ}
    (a b : Fin N → ℂ) : PlanePositive fun k => fluxWave P a b (shear k) := by
  intro s d
  let w (i j : Fin N) (x y : Fin 2 → ℤ) : Site :=
    planeSite (y - x) + ![(j.val : ℤ), -(i.val : ℤ), 0]
  let V (i : Fin N) (x : Fin 2 → ℤ) (j : Fin N) (y : Fin 2 → ℤ) : ℂ :=
    -(conj (a i * d x) * (a j * d y) * K 1 0 (w i j x y)) +
      conj (a i * d x) * (b j * d y) * K 1 1 (w i j x y - Pi.single 1 1) +
      conj (b i * d x) * (a j * d y) * K 0 0 (w i j x y + Pi.single 0 1) -
      conj (b i * d x) * (b j * d y) * K 0 1 (w i j x y + Pi.single 0 1 - Pi.single 1 1)
  have hv (x y : Fin 2 → ℤ) : conj (d x) * d y *
      (∫ k in zone, wave (Fin.cons 0 (y - x) : Site) k * fluxWave P a b (shear k)) =
        (2 * (Real.pi : ℂ))^3 * ∑ i, ∑ j, V i x j y := by
    have hm : Measurable fun k => wave (planeSite (y - x)) k * fluxWave P a b k :=
      (continuous_wave _).measurable.mul (measurable_fluxWave h a b)
    have hs := integral_shear hm (C := ∑ i, ∑ j, (‖a i‖ + ‖b i‖) * (‖a j‖ + ‖b j‖) * C) fun k => by
      rw [norm_mul, norm_wave, one_mul]
      exact norm_fluxWave_le h a b k
    simp only [wave_shear]
    rw [hs]
    have hi (i j : Fin N) : Integrable (fun k => wave (planeSite (y - x)) k *
        entry P (a i) (b i) (a j) (b j) ![(j.val : ℤ), -(i.val : ℤ), 0] k) (volume.restrict zone) :=
      integrable_wave (integrable_bounded (measurable_entry h _ _ _ _ _)
        fun k => entry_norm h _ _ _ _ _ k) _
    simp only [fluxWave, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_entry h]
    simp only [V, w, map_mul]
    ring
  have hf := hK.complex (Finset.univ ×ˢ s)
    (fun z : Fin N × (Fin 2 → ℤ) => ![(z.1.val : ℤ) + z.2 0, z.2 0, z.2 1])
    (fun z _ => by
      change z.2 0 ≤ (z.1.val : ℤ) + z.2 0
      omega) (fun z => a z.1 * d z.2) fun z => b z.1 * d z.2
  simp only [site_gap] at hf
  have hg : 0 ≤ (∑ x ∈ s, ∑ y ∈ s, ∑ i, ∑ j, V i x j y).re := by
    rw [← sum_exchange]
    refine hf.trans_eq (congrArg Complex.re ?_)
    simp only [Finset.sum_product]
    rfl
  refine (mul_nonneg (by positivity : 0 ≤ (2 * Real.pi)^3) hg).trans_eq ?_
  rw [← Complex.re_ofReal_mul]
  refine congrArg Complex.re ?_
  simp only [hv, Finset.mul_sum]
  push_cast
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
