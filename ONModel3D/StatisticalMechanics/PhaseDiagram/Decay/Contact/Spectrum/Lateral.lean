module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Law

/-! The transverse two-point function in a longitudinal field, plateau/row.md (1).
The field is a pair of sources of equal strength and opposite charge. The rotation
identity of the plane turns the row sum into the response in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_value continuous_labels table table_nonneg valueMap value_mem
  generator_coord exp_apply rotateAll value_rotate)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f p q a b g : I → ℝ} {S : Finset I} {t : ℝ}

/-- The two sources of the field. -/
def field (S : Finset I) (f : I → ℝ) (t : ℝ) : I → ℝ := (t / √2) • cut S f

omit [Fintype I] in
theorem field_nonneg (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) : 0 ≤ field S f t :=
  smul_nonneg (div_nonneg ht (Real.sqrt_nonneg _)) (cut_nonneg hf)

theorem value_smul (i j : Fin N) (s : ℝ) (b : I → ℝ) (σ : I → Spin N) :
    value i j (s • b) σ = s * value i j b σ := by
  simpa [value] using value_line i j 0 b s σ

theorem value_re (i j : Fin N) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) :
    (value i j (cut S f) σ).re = part i S f σ := by
  rw [← wave_eq, wave, part, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul]
  simp [coord]

theorem field_value (i j : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (σ : I → Spin N) :
    value i j (field S f t) σ + conj (value i j (field S f t) σ) = (t * √2 * part i S f σ : ℝ) := by
  rw [Complex.add_conj, field, value_smul, Complex.re_ofReal_mul, value_re]
  congr 1
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  linear_combination -t * part i S f σ * h

theorem continuous_part (i : Fin N) (S : Finset I) (f : I → ℝ) :
    Continuous fun σ : I → Spin N => part i S f σ := by
  have h : (fun σ : I → Spin N => part i S f σ) = fun σ => (value i i (cut S f) σ).re :=
    funext fun σ => (value_re i i S f σ).symm
  rw [h]
  exact Complex.continuous_re.comp (continuous_value i i _)

theorem integral_gibbs_real {H : (I → Spin N) → ℝ} (F : (I → Spin N) → ℝ) :
    ∫ σ, F σ ∂gibbs H = (cmean H fun σ => (F σ : ℂ)).re := by
  rw [← integral_gibbs, show (∫ σ, (F σ : ℂ) ∂gibbs H) = ((∫ σ, F σ ∂gibbs H : ℝ) : ℂ) from
    integral_ofReal, Complex.ofReal_re]

theorem mass_eq (i j : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) :
    tiltMass (gibbs (exchange u v J)) i S f t =
      load u v J i j (field S f t) (field S f t) [] [] := by
  rw [tiltMass, integral_gibbs_real, load]
  refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
  simp only [loaded, field_value, ← Complex.ofReal_exp]
  simp [labels]

/-- The transverse function is the difference of the two sign patterns. -/
theorem lateral_eq (i j : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (x y : I) :
    lateral (gibbs (exchange u v J)) i j S f t x y =
      (load u v J i j (field S f t) (field S f t) [dot x] [dot y] -
        load u v J i j (field S f t) (field S f t) [dot x, dot y] []) /
          load u v J i j (field S f t) (field S f t) [] [] := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  rw [lateral, mass_eq i j, integral_gibbs_real]
  congr 1
  have hc (x : I) : Continuous fun σ : I → Spin N => (σ x).val j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hE : Continuous fun σ : I → Spin N => (((σ x).val j * (σ y).val j *
      Real.exp (t * √2 * part i S f σ) : ℝ) : ℂ) := Complex.continuous_ofReal.comp
    (((hc x).mul (hc y)).mul (continuous_const.mul (continuous_part i S f)).rexp)
  have hl (P M : List (I → ℝ)) : Continuous fun σ : I → Spin N =>
      (loaded i j (field S f t) (field S f t) P M σ).re :=
    Complex.continuous_re.comp (continuous_loaded ..)
  rw [load, load, cmean_re hH (continuous_loaded ..), cmean_re hH (continuous_loaded ..),
    cmean_re hH hE, ← LayerBridge.Capacity.mean_const_mul,
    ← LayerBridge.Capacity.mean_sub _ (hl _ _) (hl _ _) hH]
  refine congrArg (LeeYang.mean _) (funext fun σ => ?_)
  simp only [loaded, field_value, ← Complex.ofReal_exp, Complex.re_mul_ofReal, Complex.ofReal_re]
  simp [labels, ← coord_eq, coord]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
