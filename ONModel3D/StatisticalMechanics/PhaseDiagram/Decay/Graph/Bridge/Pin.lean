module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Law

/-! Bridges that end at one site, reconnect/pin.md. In the plane two opposite labels at a
site give its squared radius. The mixture over the other colours has the same property with
the factor `2 / N`, so further bridges from the site to itself only give the factors of
the Dirichlet law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix measurable_Z measurable_act act_comm act_scale act_add)
open QuantumFieldTheory.SpinField.Critical.Charge (Transverse Residual)
open Duration Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  (g : Bridge.Graph I E) {F : Reading I} {q r : I → ℝ} (o : I)

/-- Half the number of components. -/
def half (N : ℕ+) : ℝ := (N : ℝ) / 2

theorem half_pos (N : ℕ+) : 0 < half N := div_pos (by exact_mod_cast N.pos) two_pos

theorem card_residual (h : i ≠ j) : Fintype.card (Residual i j) + 2 = N := by
  have hs := QuantumFieldTheory.SpinField.Critical.Charge.sum_residual h fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hn : ((N : ℕ) : ℝ) = Fintype.card (Residual i j) + 2 := by linarith
  exact_mod_cast hn.symm

/-- The mean planar part of the squared radius at a site is the share of two components. -/
theorem vacancy_square [DecidableEq I] (h : i ≠ j) :
    ENNReal.ofReal (half N) * blend (flat I i j) (tilt g fun _ => 1)
        (fun s => ENNReal.ofReal (s o) * Z g s) r = ENNReal.ofReal (r o) * vacancy g i j r := by
  let φ (m : Residual i j) := tilt g fun τ : I → Transverse i j => τ o m ^ 2
  have hφ (m : Residual i j) : Measurable (φ m) := measurable_tilt g
    (((EuclideanSpace.proj m).continuous.comp (continuous_apply o)).pow 2)
  have h₁ : Measurable (tilt g fun _ : I → Transverse i j => 1) := measurable_tilt g continuous_const
  let S : Reading I := fun s => ENNReal.ofReal (s o) * Z g s
  have hS : Measurable S := (measurable_pi_apply o).ennreal_ofReal.mul (measurable_Z g)
  have hi (m : Residual i j) : 2 * blend (flat I i j) (φ m) (Z g) r =
      blend (flat I i j) (tilt g fun _ => 1) S r := isotropic g h m o r
  have hs : ∑ m, blend (flat I i j) (φ m) (Z g) r +
      blend (flat I i j) (tilt g fun _ => 1) S r = ENNReal.ofReal (r o) * vacancy g i j r := by
    rw [vacancy, ← blend_scale _ h₁ (measurable_Z g)]
    simp only [blend]
    rw [← lintegral_finsetSum _ fun m _ => measurable_slice (hφ m) (measurable_Z g) r,
      ← lintegral_add_left (Finset.measurable_fun_sum _ fun m _ =>
        measurable_slice (hφ m) (measurable_Z g) r)]
    refine lintegral_congr fun τ => ?_
    by_cases ht : τ ∈ inside r
    · simp only [indicator_of_mem ht]
      have hn : ∑ m : Residual i j, τ o m ^ 2 = ‖τ o‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun m _ => by rw [Real.norm_eq_abs, sq_abs]
      have hp : ∑ m, φ m τ = ENNReal.ofReal (‖τ o‖ ^ 2) * tilt g (fun _ => 1) τ := by
        rw [← hn, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        change ENNReal.ofReal (τ o m ^ 2 * _) = _ * ENNReal.ofReal (1 * _)
        rw [one_mul, ENNReal.ofReal_mul (sq_nonneg _)]
      have ho : ENNReal.ofReal (r o) = ENNReal.ofReal (‖τ o‖ ^ 2) +
          ENNReal.ofReal (rest r τ o) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (rest_pos ht o).le, rest, add_sub_cancel]
      rw [← Finset.sum_mul, hp, ho]
      change _ + tilt g (fun _ => 1) τ * (ENNReal.ofReal (rest r τ o) * Z g (rest r τ)) = _
      ring
    · simp only [indicator_of_notMem ht, Finset.sum_const_zero, add_zero]
  have hk : ENNReal.ofReal (half N) = (Fintype.card (Residual i j) : ℝ≥0∞) / 2 + 1 := by
    have hc : half N = (Fintype.card (Residual i j) : ℝ) / 2 + 1 := by
      have hn : ((N : ℕ) : ℝ) = Fintype.card (Residual i j) + 2 := by
        exact_mod_cast (card_residual h).symm
      rw [half, hn]
      ring
    rw [hc, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hm (m : Residual i j) : blend (flat I i j) (φ m) (Z g) r =
      blend (flat I i j) (tilt g fun _ => 1) S r / 2 := by
    rw [← hi m, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [← hs]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hk, add_mul, one_mul, div_eq_mul_inv, div_eq_mul_inv]
  ring

variable [DecidableEq I]

/-- The planar vacuum with one bridge from a site to itself. -/
theorem act_loop (hq : 0 ≤ q) : act (mix g (Pi.single o 1) (Pi.single o 1)) (Z g) q =
    ENNReal.ofReal (q o) * Z g q := by
  have h₁ := value_square g hq o 1
  have h₂ := pull g hq o (MvPolynomial.X (Sum.inr o) * 1)
  have hd (b : I) : MvPolynomial.pderiv (Sum.inr b) (MvPolynomial.X (Sum.inr o) * 1 : Cut.Poly I) =
      if b = o then 1 else 0 := by
    rw [mul_one]
    split
    · rename_i hb
      rw [hb, MvPolynomial.pderiv_X_self]
    · rename_i hb
      exact MvPolynomial.pderiv_X_of_ne (by simpa using Ne.symm hb)
  rw [h₁, value_one, Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun b _ hb => by
    rw [hd, ite_eq_right hb, map_zero]; exact Bridge.Chain.Marks.act_zero _ _, hd, ite_eq_left rfl,
    show Duration.Cut.value g 1 = Z g from funext (value_one g)] at h₂
  rw [single_pair, h₂]

/-- The vacuum of the vector model with one bridge from a site to itself. -/
theorem act_vacancy (h : i ≠ j) :
    ENNReal.ofReal (half N) * act (mix g (Pi.single o 1) (Pi.single o 1)) (vacancy g i j) r =
      ENNReal.ofReal (r o) * vacancy g i j r := by
  rw [vacancy, act_blend _ _ (measurable_tilt g continuous_const) (measurable_Z g),
    blend_congr _ fun s hs _ => act_loop g o hs]
  exact vacancy_square g o h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
