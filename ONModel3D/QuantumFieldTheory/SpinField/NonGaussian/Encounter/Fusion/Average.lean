module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Expansion
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Translation and Cauchy–Schwarz in switch/visit/macro.md.
We average over the inner half box, so all differences used by the
second harmonic remain in the original box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {x u : Site}

theorem rawFusion_translate_le (hν : IsFreeBoundaryState β ν)
    (hx : x ∈ box R) (hu : u ∈ box (R/2)) :
    rawFusion ν R x ≤ rawFusion ν (3*R) u := by
  let v := u - x
  let f : Site → Site := fun a => v + a
  have hinj : Set.InjOn f ↑(box R) := fun _ _ _ _ he => add_left_cancel he
  have hs : (box R).image f ⊆ box (3*R) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    apply (Pressure.box_mem_iff _ _).mpr
    intro i
    have h₁ := (Pressure.box_mem_iff _ _).mp ha i
    have h₂ := (Pressure.box_mem_iff _ _).mp hx i
    have h₃ := (Pressure.box_mem_iff _ _).mp hu i
    simp only [f, v, Pi.add_apply, Pi.sub_apply]
    omega
  have ht (a c : Site) :
      Bridge.fourPoint ν a c x x = Bridge.fourPoint ν (f a) (f c) u u := by
    have hp (y : Site) : Continuous fun σ : SpinConfiguration 2 => XY.point (σ y) :=
      XY.point.continuous.comp (continuous_apply _)
    have he := integral_translate v ν
      (XY.continuous_re.comp (((hp a).mul (hp c)).div' ((hp x).mul (hp x))))
    rw [(translationInvariant_iff _).mp (Threshold.state_of_free hν).stationary v] at he
    simpa only [Bridge.fourPoint, Function.comp_apply, Pi.div_apply, Pi.mul_apply, f, shift, v, sub_add_cancel] using he
  have hrow (a : Site) :
      ∑ c ∈ box R, Bridge.fourPoint ν a c x x ≤
        ∑ c ∈ box (3*R), Bridge.fourPoint ν (f a) c u u := by
    simp only [ht]
    rw [← Finset.sum_image (f := fun c => Bridge.fourPoint ν (f a) c u u) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs
      fun c _ _ => point_fusion_nonneg hν _ c u
  refine (Finset.sum_le_sum (s := box R) (fun a _ => hrow a)).trans ?_
  rw [← Finset.sum_image (f := fun a => ∑ c ∈ box (3*R), Bridge.fourPoint ν a c u u) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ =>
    Finset.sum_nonneg fun c _ => point_fusion_nonneg hν a c u

/-- Complex sum of the second harmonic in a finite test region. -/
def secondTotal (D : Finset Site) (σ : SpinConfiguration 2) : ℂ :=
  ∑ y ∈ D, (XY.point (σ y) : ℂ)^2

theorem continuous_secondTotal (D : Finset Site) : Continuous (secondTotal D) :=
  continuous_finsetSum D fun x _ =>
    (continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))).pow 2

theorem secondTotal_sq (hν : IsFreeBoundaryState β ν) (D : Finset Site) :
    (∫ σ, ‖secondTotal D σ‖^2 ∂ν.toMeasure) =
      ∑ y ∈ D, ∑ z ∈ D, Charge.kernel ν (y-z) := by
  let T (y z : Site) (σ : SpinConfiguration 2) := XY.re ((XY.point (σ y) / XY.point (σ z))^2)
  have hi (y z) : Integrable (T y z) ν.toMeasure :=
    (Charge.continuous_dipole y z).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ‖secondTotal D σ‖^2 = ∑ y ∈ D, ∑ z ∈ D, T y z σ := by
    have h : ‖secondTotal D σ‖^2 = (secondTotal D σ * conj (secondTotal D σ)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h, secondTotal, map_sum, Finset.sum_mul_sum]
    simp only [T, Complex.re_sum, XY.re, div_eq_mul_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj, Circle.coe_pow, map_pow, mul_pow]
  simp only [he]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun z _ => hi y z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun z _ => hi y z)]
  exact Finset.sum_congr rfl fun z _ => Charge.integral_kernel hν y z

theorem secondTotal_sq_le (hν : IsFreeBoundaryState β ν) {D : Finset Site}
    (hd : ∀ y ∈ D, ∀ z ∈ D, y - z ∈ box R) :
    (∫ σ, ‖secondTotal D σ‖^2 ∂ν.toMeasure) ≤ D.card * Charge.mass ν R := by
  rw [secondTotal_sq hν]
  refine (Finset.sum_le_card_nsmul D _ (Charge.mass ν R) ?_).trans_eq (nsmul_eq_mul _ _)
  intro y hy
  have hi : Set.InjOn (fun z => y - z) ↑D := fun _ _ _ _ he => sub_right_injective he
  rw [← Finset.sum_image (f := Charge.kernel ν) hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => Charge.kernel_nonneg hν _
  intro i hi
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
  exact hd y hy z hz

theorem sum_rawFusion_sq_le (hν : IsFreeBoundaryState β ν) (n : ℕ) (D : Finset Site) :
    (∑ y ∈ D, rawFusion ν n y)^2 ≤
      (∫ σ, ‖secondTotal D σ‖^2 ∂ν.toMeasure) *
      ∫ σ, ‖Charge.total n σ‖^4 ∂ν.toMeasure := by
  have hc (y) : Continuous fun σ : SpinConfiguration 2 =>
      ((Charge.total n σ)^2 * conj (XY.point (σ y) : ℂ)^2).re :=
    Complex.continuous_re.comp (((Charge.continuous_total _).pow 2).mul
      ((continuous_star.comp (continuous_subtypeVal.comp
        (XY.point.continuous.comp (continuous_apply y)))).pow 2))
  have hsum : ∑ y ∈ D, rawFusion ν n y =
      ∫ σ, ((Charge.total n σ)^2 * conj (secondTotal D σ)).re ∂ν.toMeasure := by
    simp only [rawFusion_eq_integral, secondTotal, map_sum, map_pow, Finset.mul_sum, Complex.re_sum]
    rw [integral_finsetSum _ (fun y _ =>
      (hc y).integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hnonneg := Finset.sum_nonneg (s := D) fun y _ => rawFusion_nonneg hν n y
  have htotal := (Charge.continuous_total n).norm.pow 2
  have hsecond := (continuous_secondTotal D).norm
  have hle : ∑ y ∈ D, rawFusion ν n y ≤
      ∫ σ, ‖Charge.total n σ‖^2 * ‖secondTotal D σ‖ ∂ν.toMeasure := by
    rw [hsum]
    refine integral_mono ?_
      ((htotal.mul hsecond).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
    · exact (Complex.continuous_re.comp (((Charge.continuous_total n).pow 2).mul
        (continuous_star.comp (continuous_secondTotal D)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_pow, Complex.norm_conj])
  refine (pow_le_pow_left₀ hnonneg hle 2).trans ?_
  simpa only [Pi.pow_apply, ← pow_mul, show 2*2 = 4 from rfl] using
    Infrared.integral_product_sq_le ν htotal hsecond

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
