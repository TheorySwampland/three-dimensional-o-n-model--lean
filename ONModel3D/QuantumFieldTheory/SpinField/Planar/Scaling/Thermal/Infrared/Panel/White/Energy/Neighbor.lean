module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion.Moment

/-! Replacing every factor of an exterior-tested product by its own heat-bath mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Neighbor

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open scoped BigOperators
local notation "Ω" => SpinConfiguration 2

variable {ι : Type*} {μ : Measure Ω} {β : ℝ} {D : ι → Finset Site}
    {W : Finset Site} {x : ι → Ω → ℝ} {u : Ω → ℝ} {A : ℝ}

/-- Each update fixes the exterior test and both versions of every other factor. -/
theorem integral_product (S : Finset ι) (hx : ∀ i, Test (x i) 1)
    (hs : ∀ i ∈ S, Stable β (D i) μ)
    (hbefore : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → DependsOn (x j) (D i : Set Site)ᶜ)
    (hafter : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      DependsOn (update β (D j) (x j)) (D i : Set Site)ᶜ)
    (hu : Test u A) (hU : ∀ i ∈ S, DependsOn u (D i : Set Site)ᶜ) :
    (∫ σ, (∏ i ∈ S, x i σ) * u σ ∂μ) =
      ∫ σ, (∏ i ∈ S, update β (D i) (x i) σ) * u σ ∂μ := by
  classical
  induction S using Finset.induction_on generalizing u A with
  | empty => simp
  | @insert i S hi ih =>
    have his : i ∈ insert i S := mem_insert_self i S
    let p : Ω → ℝ := fun σ => (∏ j ∈ S, x j σ) * u σ
    let v := update β (D i) (x i)
    have hp : Test p (1 * A) := (Deletion.product_test hx S).mul hu
    have hpD : DependsOn p (D i : Set Site)ᶜ := by
      intro σ τ he
      dsimp only [p]
      rw [hU i his he]
      congr 1
      exact prod_congr rfl fun j hj =>
        hbefore i his j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) he
    have hv : Test v 1 := update_test β (D i) (hx i)
    have hvD (j : ι) (hj : j ∈ S) : DependsOn v (D j : Set Site)ᶜ :=
      hafter j (mem_insert_of_mem hj) i his (fun h => hi (h ▸ hj))
    have hstep := (hs i his).pair hp hpD (hx i)
    have hrest := ih (fun j hj => hs j (mem_insert_of_mem hj))
      (fun j hj k hk => hbefore j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj k hk => hafter j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (hu.mul hv) (fun j hj _ _ he =>
        congrArg₂ (· * ·) (hU j (mem_insert_of_mem hj) he) (hvD j hj he))
    simp only [prod_insert hi]
    calc
      _ = ∫ σ, p σ * x i σ ∂μ := integral_congr_ae (ae_of_all _ fun σ => by
        dsimp only [p]
        ring)
      _ = ∫ σ, (∏ j ∈ S, x j σ) * (u σ * v σ) ∂μ := by
        simpa only [p, v, mul_assoc] using hstep
      _ = _ := hrest.trans (integral_congr_ae (ae_of_all _ fun σ => by
        change (∏ j ∈ S, update β (D j) (x j) σ) * (u σ * v σ) =
          (v σ * ∏ j ∈ S, update β (D j) (x j) σ) * u σ
        ring))

variable [IsFiniteMeasure μ]

theorem predict_product (S : Finset ι) (hx : ∀ i, Test (x i) 1)
    (hs : ∀ i ∈ S, Stable β (D i) μ) (hW : ∀ i ∈ S, Disjoint W (D i))
    (hbefore : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → DependsOn (x j) (D i : Set Site)ᶜ)
    (hafter : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      DependsOn (update β (D j) (x j)) (D i : Set Site)ᶜ) :
    predict μ W (fun τ => ∏ i ∈ S, x i τ) =ᵐ[μ]
      predict μ W (fun τ => ∏ i ∈ S, update β (D i) (x i) τ) := by
  let p : Ω → ℝ := fun σ => ∏ i ∈ S, x i σ
  let q : Ω → ℝ := fun σ => ∏ i ∈ S, update β (D i) (x i) σ
  let r : Ω → ℝ := fun σ => predict μ W p σ - predict μ W q σ
  have hp : Test p 1 := Deletion.product_test hx S
  have hq : Test q 1 := Deletion.product_test (fun i => update_test β (D i) (hx i)) S
  have hP := predict_test μ W hp
  have hQ := predict_test μ W hq
  have hr : Test r 2 := difference hP hQ
  have hrW : DependsOn r (W : Set Site) := fun _ _ he =>
    congrArg₂ (· - ·) (predict_local μ W p he) (predict_local μ W q he)
  have he := integral_product S hx hs hbefore hafter hr (fun i hi =>
    hrW.mono fun j hj => Finset.disjoint_left.mp (hW i hi) hj)
  change (∫ σ, p σ * r σ ∂μ) = ∫ σ, q σ * r σ ∂μ at he
  rw [pair μ hp hr hrW, pair μ hq hr hrW] at he
  have hz : (∫ σ, r σ ^ 2 ∂μ) = 0 := by
    simp_rw [show ∀ σ, r σ ^ 2 = predict μ W p σ * r σ - predict μ W q σ * r σ
      from fun σ => by rw [← sub_mul, pow_two]]
    rw [integral_sub (hP.mul hr |>.integrable μ) (hQ.mul hr |>.integrable μ), he, sub_self]
  have hi : Integrable (fun σ => r σ ^ 2) μ := by
    simpa only [pow_two] using (hr.mul hr).integrable μ
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun σ => sq_nonneg (r σ)) hi).mp hz] with σ hσ
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hσ)

theorem predict_bound (S : Finset ι) (hx : ∀ i, Test (x i) 1)
    (hs : ∀ i ∈ S, Stable β (D i) μ) (hW : ∀ i ∈ S, Disjoint W (D i))
    (hbefore : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → DependsOn (x j) (D i : Set Site)ᶜ)
    (hafter : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      DependsOn (update β (D j) (x j)) (D i : Set Site)ᶜ)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ σ, |update β (D i) (x i) σ| ≤ C i) :
    ∀ᵐ σ ∂μ, |predict μ W (fun τ => ∏ i ∈ S, x i τ) σ| ≤ ∏ i ∈ S, C i := by
  let q : Ω → ℝ := fun σ => ∏ i ∈ S, update β (D i) (x i) σ
  have hq : Test q (∏ i ∈ S, C i) := by
    refine ⟨(Deletion.product_test (fun i => update_test β (D i) (hx i)) S).1, fun σ => ?_⟩
    dsimp only [q]
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hC i hi σ)
  filter_upwards [predict_product S hx hs hW hbefore hafter] with σ hσ
  rw [hσ]
  exact (predict_test μ W hq).2 σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Neighbor
end
