module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.FieldBound

/-! Fourier estimates for vector spins. The characters, dispersion and
Dirichlet identities are those of the same finite dyadic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

abbrev Frequency (k : ℕ) := AddChar (DyadicTorus k) ℂ

theorem parseval {T : Type} [Fintype T] [AddCommGroup T] (f : T → ℝ) :
    (∑ χ : AddChar T ℂ, Complex.normSq (finiteTorusFourierCoeff f χ)) =
      Fintype.card T * ∑ x, f x ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [← Complex.mul_conj]
  have he (χ : AddChar T ℂ) : (starRingEnd ℂ) (finiteTorusFourierCoeff f χ) =
      ∑ x, (f x : ℂ) * (starRingEnd ℂ) (χ x) := by
    simp only [finiteTorusFourierCoeff,map_sum,map_mul,Complex.conj_ofReal]
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (f x : ℂ) * ∑ χ : AddChar T ℂ,
          finiteTorusFourierCoeff f χ * (starRingEnd ℂ) (χ x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [finiteTorusFourierCoeff_sum_mul_conj]
      push_cast
      ring

def modeSquare (j : Fin N) (χ : Frequency k) (η : Config N k) : ℝ :=
  Complex.normSq (finiteTorusFourierCoeff (component η j) χ)

theorem continuous_modeSquare (j : Fin N) (χ : Frequency k) : Continuous (modeSquare j χ) :=
  Complex.continuous_normSq.comp (continuous_finsetSum _ fun x _ =>
    (Complex.continuous_ofReal.comp (continuous_component j x)).mul continuous_const)

theorem integrable_modeSquare (j : Fin N) (χ : Frequency k)
    (ρ : ProbabilityMeasure (Config N k)) : Integrable (modeSquare j χ) ρ.toMeasure :=
  (continuous_modeSquare j χ).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem modeSquare_zero (j : Fin N) (η : Config N k) :
    modeSquare j 0 η = (∑ x, component η j x)^2 := by
  simp only [modeSquare,finiteTorusFourierCoeff,AddChar.zero_apply,mul_one,← Complex.ofReal_sum,
    Complex.normSq_ofReal,sq]

theorem dirichlet_mode (j : Fin N) (χ : Frequency k) (η : Config N k) :
    isingTorusDirichletBilinear (component η j) (fun x => (χ x).re) ^ 2 +
      isingTorusDirichletBilinear (component η j) (fun x => (χ x).im) ^ 2 =
        isingTorusCharacterDispersion χ ^ 2 * modeSquare j χ η := by
  rw [isingTorusDirichletBilinear_re_addChar,isingTorusDirichletBilinear_im_addChar,
    modeSquare,finiteTorusFourierCoeff,Complex.normSq_apply]
  ring

theorem modeSquare_bound (hβ : 0 < β) (j : Fin N) (χ : Frequency k) (hχ : χ ≠ 0) :
    (∫ η, modeSquare j χ η ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Fintype.card (DyadicTorus k) / (β * isingTorusCharacterDispersion χ) := by
  let ρ := torusLaw N β (dyadicProjection k)
  have hi (f : DyadicTorus k → ℝ) :
      Integrable (fun η => isingTorusDirichletBilinear (component η j) f ^ 2) ρ.toMeasure := by
    have hc : Continuous fun η => isingTorusDirichletBilinear (component η j) f :=
      continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
        ((continuous_component j x).sub (continuous_component j (x + isingTorusStep i))).mul
          continuous_const
    exact (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := add_le_add (component_second_moment hβ j (fun x => (χ x).re))
    (component_second_moment hβ j (fun x => (χ x).im))
  rw [← integral_add (hi _) (hi _),← add_div,isingTorusDirichlet_re_add_im_addChar] at he
  simp only [dirichlet_mode j χ,integral_const_mul] at he
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ hχ
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp
  exact he.trans_eq (by field_simp)

theorem sum_coordinate_sq (v : SpinSpace N) : (∑ j, v j ^ 2) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [Real.inner_apply,sq]

theorem sum_modeSquare (η : Config N k) :
    (∑ j, ∑ χ : Frequency k, modeSquare j χ η) = (Fintype.card (DyadicTorus k) : ℝ)^2 := by
  simp only [modeSquare,parseval,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (x) : (∑ j, component η j x ^ 2) = 1 := by
    rw [show (∑ j, component η j x ^ 2) = ‖(η x).val‖ ^ 2 from sum_coordinate_sq _,
      norm_eq_of_mem_sphere,one_pow]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [sq]

theorem sum_modeSquare_zero (η : Config N k) :
    (∑ j, modeSquare j 0 η) = (Fintype.card (DyadicTorus k) : ℝ)^2 * ‖torusMean η‖ ^ 2 := by
  let v := ∑ x, (η x).val
  have he (j : Fin N) : modeSquare j 0 η = v j ^ 2 := by
    rw [modeSquare_zero]
    let π : SpinSpace N →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
    exact congrArg (fun z : ℝ => z^2)
      (map_sum π (fun x => (η x).val) (Finset.univ : Finset (DyadicTorus k))).symm
  simp only [he,sum_coordinate_sq]
  have hc : (Fintype.card (DyadicTorus k) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change ‖v‖ ^ 2 = _ * ‖(Fintype.card (DyadicTorus k) : ℝ)⁻¹ • v‖ ^ 2
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

theorem nonzero_mode_identity (η : Config N k) :
    (∑ j, ∑ χ ∈ (Finset.univ : Finset (Frequency k)).erase 0, modeSquare j χ η) =
      (Fintype.card (DyadicTorus k) : ℝ)^2 * (1 - ‖torusMean η‖ ^ 2) := by
  have he (j : Fin N) := Finset.sum_erase_add Finset.univ (fun χ => modeSquare j χ η)
    (Finset.mem_univ (0 : Frequency k))
  have ht := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ) (fun j _ => he j)
  rw [Finset.sum_add_distrib,sum_modeSquare_zero,sum_modeSquare] at ht
  rw [mul_sub,mul_one]
  exact eq_sub_of_add_eq ht

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
