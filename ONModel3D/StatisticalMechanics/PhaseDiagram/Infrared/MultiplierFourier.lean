module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Multiplier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period
import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockFourier

/-! Diagonalization of scalar gradients and the positive Laplacian.
The Fourier coefficients are unnormalized. The zero character contributes
zero to the Dirichlet form and is removed before dividing by dispersion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open StatMech.FrontierA

variable {k : ℕ}

theorem fourier_torusLaplace (f : DyadicTorus k → ℝ) (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (torusLaplace f) χ =
      (isingTorusCharacterDispersion χ : ℂ) * finiteTorusFourierCoeff f χ := by
  apply Complex.ext
  · conv_rhs => rw [Complex.re_ofReal_mul,finiteTorusFourierCoeff,
      ← isingTorusDirichletBilinear_re_addChar]
    simp only [finiteTorusFourierCoeff,Complex.re_sum,Complex.re_ofReal_mul,
      torus_dirichlet_laplace,torusLaplace,Finset.sum_mul]
  · conv_rhs => rw [Complex.im_ofReal_mul,finiteTorusFourierCoeff,
      ← isingTorusDirichletBilinear_im_addChar]
    simp only [finiteTorusFourierCoeff,Complex.im_sum,Complex.im_ofReal_mul,
      torus_dirichlet_laplace,torusLaplace,Finset.sum_mul]

theorem fourier_torusWalk (f : DyadicTorus k → ℝ) (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (torusWalk f) χ =
      ((1 - isingTorusCharacterDispersion χ / 12 : ℝ) : ℂ) * finiteTorusFourierCoeff f χ := by
  calc
    _ = finiteTorusFourierCoeff f χ - finiteTorusFourierCoeff (torusLaplace f) χ / 12 := by
      simp only [torusWalk,finiteTorusFourierCoeff,Complex.ofReal_sub,Complex.ofReal_div,
        Complex.ofReal_ofNat,sub_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,Finset.sum_div]
    _ = _ := by
      rw [fourier_torusLaplace]
      push_cast
      ring

theorem fourier_torusWalk_iterate (n : ℕ) (f : DyadicTorus k → ℝ) (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (torusWalk^[n] f) χ =
      (((1 - isingTorusCharacterDispersion χ / 12) ^ n : ℝ) : ℂ) * finiteTorusFourierCoeff f χ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',fourier_torusWalk,ih,
      pow_succ' (1 - isingTorusCharacterDispersion χ / 12) n,Complex.ofReal_mul,mul_assoc]

/-- The telescoping identity holds even at zero frequency. -/
theorem dispersion_mul_fourier_torusPotential (n : ℕ) (f : DyadicTorus k → ℝ)
    (χ : Periodic.Frequency k) :
    (isingTorusCharacterDispersion χ : ℂ) * finiteTorusFourierCoeff (torusPotential n f) χ =
      ((1 - (1 - isingTorusCharacterDispersion χ / 12) ^ n : ℝ) : ℂ) *
        finiteTorusFourierCoeff f χ := by
  induction n with
  | zero => simp [torusPotential_zero,finiteTorusFourierCoeff]
  | succ n ih =>
    have he : finiteTorusFourierCoeff (torusPotential (n+1) f) χ =
        finiteTorusFourierCoeff (torusPotential n f) χ +
          finiteTorusFourierCoeff (torusWalk^[n] f) χ / 12 := by
      simp only [finiteTorusFourierCoeff,torusPotential_succ,Complex.ofReal_add,Complex.ofReal_div,
        Complex.ofReal_ofNat,add_mul,div_mul_eq_mul_div,Finset.sum_add_distrib,Finset.sum_div]
    rw [he,mul_add,ih,fourier_torusWalk_iterate,
      pow_succ (1 - isingTorusCharacterDispersion χ / 12) n]
    push_cast
    ring

theorem fourier_torusEdge (f : DyadicTorus k → ℝ) (i : Fin 3) (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (fun y => f y - f (y + isingTorusStep i)) χ =
      finiteTorusFourierCoeff f χ * (starRingEnd ℂ) (1 - χ (isingTorusStep i)) := by
  rw [map_sub,map_one,mul_sub,mul_one,← Periodic.fourier_translate]
  simp only [finiteTorusFourierCoeff,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]

theorem dirichlet_parseval (f : DyadicTorus k → ℝ) :
    (Fintype.card (DyadicTorus k) : ℝ) * isingTorusDirichlet f =
      ∑ χ : Periodic.Frequency k,
        Complex.normSq (finiteTorusFourierCoeff f χ) * isingTorusCharacterDispersion χ := by
  have hi (i : Fin 3) :
      (Fintype.card (DyadicTorus k) : ℝ) * ∑ y, (f y - f (y + isingTorusStep i)) ^ 2 =
        ∑ χ : Periodic.Frequency k,
          Complex.normSq (finiteTorusFourierCoeff f χ) * Complex.normSq (1 - χ (isingTorusStep i)) := by
    rw [← Periodic.parseval (fun y => f y - f (y + isingTorusStep i))]
    simp only [fourier_torusEdge,Complex.normSq_mul,Complex.normSq_conj]
  unfold isingTorusDirichlet isingTorusDirichletBilinear
  rw [Finset.sum_comm,Finset.mul_sum]
  simp_rw [← sq,hi]
  rw [Finset.sum_comm]
  simp only [isingTorusCharacterDispersion,Finset.mul_sum]

theorem dirichlet_nonzero (f : DyadicTorus k → ℝ) :
    isingTorusDirichlet f =
      (∑ χ ∈ (Finset.univ : Finset (Periodic.Frequency k)).erase 0,
        Complex.normSq (finiteTorusFourierCoeff f χ) * isingTorusCharacterDispersion χ) /
      (Fintype.card (DyadicTorus k) : ℝ) := by
  have hc : (Fintype.card (DyadicTorus k) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : isingTorusCharacterDispersion (0 : Periodic.Frequency k) = 0 := by
    simp [isingTorusCharacterDispersion]
  rw [eq_div_iff hc,mul_comm,dirichlet_parseval]
  have h := Finset.sum_erase_add Finset.univ (fun χ : Periodic.Frequency k =>
    Complex.normSq (finiteTorusFourierCoeff f χ) * isingTorusCharacterDispersion χ)
    (Finset.mem_univ 0)
  rwa [hz,mul_zero,add_zero,eq_comm] at h

theorem torusPotential_mode (n : ℕ) (f : DyadicTorus k → ℝ) (χ : Periodic.Frequency k)
    (hχ : χ ≠ 0) :
    Complex.normSq (finiteTorusFourierCoeff (torusPotential n f) χ) *
        isingTorusCharacterDispersion χ =
      Complex.normSq (finiteTorusFourierCoeff f χ) / isingTorusCharacterDispersion χ *
        (1 - (1 - isingTorusCharacterDispersion χ / 12) ^ n) ^ 2 := by
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ hχ
  have he := congrArg Complex.normSq (dispersion_mul_fourier_torusPotential n f χ)
  rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal] at he
  rw [div_mul_eq_mul_div,eq_div_iff hd.ne']
  exact (show _ = isingTorusCharacterDispersion χ * isingTorusCharacterDispersion χ *
    Complex.normSq (finiteTorusFourierCoeff (torusPotential n f) χ) by ring).trans
      (he.trans (by ring))

theorem dirichlet_torusPotential (n : ℕ) (f : DyadicTorus k → ℝ) :
    isingTorusDirichlet (torusPotential n f) =
      (∑ χ ∈ (Finset.univ : Finset (Periodic.Frequency k)).erase 0,
        Complex.normSq (finiteTorusFourierCoeff f χ) / isingTorusCharacterDispersion χ *
          (1 - (1 - isingTorusCharacterDispersion χ / 12) ^ n) ^ 2) /
      (Fintype.card (DyadicTorus k) : ℝ) := by
  rw [dirichlet_nonzero]
  exact congrArg (· / (Fintype.card (DyadicTorus k) : ℝ))
    (Finset.sum_congr rfl fun χ hχ => torusPotential_mode n f χ (Finset.mem_erase.mp hχ).1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
