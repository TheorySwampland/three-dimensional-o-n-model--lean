module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Bond
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tiling

/-! Averaging the spin weight over the chosen planar angles
recovers the tilted angular partition, with the visible exchange fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open QuantumFieldTheory.SpinField.Critical.Charge
open Large (prismMap uniform)
open Large.Plane (tablePartition charge coupling visibleExchange place radius shifted tableWeight)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {i j : Fin N}

def table (β : ℝ) (p : Site →+ T) (i j : Fin N) (t : ℝ) (A : T × Fin 3 → ℝ) (σ : T → Spin N) : ℝ :=
  (tablePartition (charge Prod.fst (Large.target p)) (coupling i j Prod.fst (Large.target p) A 0 σ)
    (Sum.elim (fun k => t * uniform k) 0)).re *
  Real.exp (visibleExchange i j Prod.fst (Large.target p) (fun _ => β) σ)

theorem continuous_weight (β : ℝ) (p : Site →+ T) (i j : Fin N) (t : ℝ) :
    Continuous (weight β p i j t) :=
  (Large.Plane.continuous_twist _).cexp.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_torusEnergy N p)).rexp)

theorem weight_place (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (t : ℝ)
    (σ : T → Spin N) (z : T → Circle) :
    weight β p i j t (place hij σ z) =
      tableWeight (charge Prod.fst (Large.target p))
        (coupling i j Prod.fst (Large.target p) (fun _ => β) 0 σ)
        (Sum.elim (fun k => t * uniform k) 0) z *
      (Real.exp (visibleExchange i j Prod.fst (Large.target p) (fun _ => β) σ) : ℂ) := by
  have he : Large.action (N := N) β p =
      Large.Plane.energy i Prod.fst (Large.target p) (fun _ => β) 0 0 := by
    rw [← Large.Cylinder.exchange_torus]
    funext η
    simp [Large.Plane.energy, projection]
  rw [weight, he, Large.Plane.exp_energy_place hij (fun _ _ => rfl), Pi.zero_apply, add_zero,
    Complex.ofReal_mul, ← Large.Plane.exp_twist_place hij]
  ring

omit [AddCommGroup T] in
theorem angle_average (hij : i ≠ j) {F : (T → Spin N) → ℝ} (hF : Continuous F) :
    (∫ σ, ∫ z, F (place hij σ z) ∂XY.product T ∂prior T N) =
      ∫ σ, F σ ∂prior T N := by
  have h := Large.Plane.continuous_integral (G := fun σ z => F (place hij σ z))
    (hF.comp (Large.Plane.continuous_place hij))
  refine Eq.trans (integral_joined T hij h) ?_
  rw [integral_joined T hij hF]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Large.Plane.place_joined, integral_const, probReal_univ, one_smul]

theorem integral_table (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (t : ℝ) (A : T × Fin 3 → ℝ)
    {W : (T → Spin N) → ℂ} (hW : Continuous W)
    (hw : ∀ σ z, W (place hij σ z) =
      tableWeight (charge Prod.fst (Large.target p)) (coupling i j Prod.fst (Large.target p) A 0 σ)
        (Sum.elim (fun k => t * uniform k) 0) z *
      (Real.exp (visibleExchange i j Prod.fst (Large.target p) (fun _ => β) σ) : ℂ)) :
    (∫ σ, table β p i j t A σ ∂prior T N) = (∫ σ, W σ ∂prior T N).re := by
  have hi : Integrable W (prior T N) := hW.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Eq.trans ?_ ((angle_average hij (show Continuous fun σ => (W σ).re from
    Complex.continuous_re.comp hW)).trans (integral_re hi))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [table, Large.Plane.re_tablePartition, hw, Complex.re_mul_ofReal, integral_mul_const]

theorem table_eq (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (t : ℝ) :
    (∫ σ, table β p i j t (fun _ => β) σ ∂prior T N) = Z β p i j t :=
  integral_table hij β p t _ (continuous_weight β p i j t) (weight_place hij β p t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
