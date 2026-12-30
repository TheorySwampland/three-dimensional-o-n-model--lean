module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The product bound for the selected analytic function allows a
different physical wall at every insertion, directly on the
original filter of sampled lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Stress.Fixed.Gap.Compact (ProductControl eventually_apartAt representatives)

variable {m : ℕ} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Fin m → Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Config 2 m → ℝ} {C : ℝ}
    {r M : Fin m → ℝ} {y : Config 2 m}

theorem Reads.price (h : Reads u (mesh ∘ N) (product ν X) G) (hn : Tendsto N u atTop)
    (hc : ProductControl ν C) (hC : 0 < C) (hr : ∀ i, 0 < r i)
    (hsep : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j))
    (hp : ∀ i, Priced ↑u (fun j => ⌊r i * N j⌋₊) (fun j => X j i) (M i)) :
    |G y| ≤ C ^ m * ∏ i, M i := by
  have hy : Function.Injective y := by
    intro i j he
    by_contra hn
    have ht : 10 * (r i + r j) < dist (y i) (y j) := hsep hn
    rw [he, dist_self] at ht
    exact ht.not_ge (by have := hr i; have := hr j; positivity)
  let x := fun k => Stencil.site (mesh k) ∘ y
  let q := fun (k : ℕ) i => ⌊r i * k⌋₊
  have hx := representatives mesh_vanishing y
  have hq := eventually_apartAt (a := mesh) (x := x) (q := q)
    hsep hx (fun i => Gap.PointSource.fraction_limit tendsto_id (hr i))
  have h₂ : ∀ᶠ k in atTop, ∀ i, 2 ≤ q k i :=
    eventually_all.mpr fun i => (Gap.fraction_grows tendsto_id (hr i)).eventually_ge_atTop 2
  refine le_of_tendsto (h.moving (x := x ∘ N) hy (hx.comp hn)).abs ?_
  filter_upwards [hn.eventually hq, hn.eventually h₂, eventually_all.mpr hp] with j hj hk hl
  have hv := hc hk hj (fun i => (hl i).1) (fun i => (hl i).2.1)
  exact hv.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) (fun i _ => (hl i).2.2))
    (pow_nonneg hC.le _))

theorem Reads.uniform_price (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > 0, ∀ {m : ℕ} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Fin m → Observable}
      {G : Config 2 m → ℝ} {r M : Fin m → ℝ} {y : Config 2 m},
        Reads u (mesh ∘ N) (product ν X) G → Tendsto N u atTop → (∀ i, 0 < r i) →
        (Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j)) →
        (∀ i, Priced ↑u (fun j => ⌊r i * N j⌋₊) (fun j => X j i) (M i)) →
        |G y| ≤ C ^ m * ∏ i, M i := by
  obtain ⟨D, hD, hd⟩ := Gap.Compact.productControl hν ht
  exact ⟨D, hD, fun {_ _ _ _ _ _ _ _} h hn => h.price hn hd hD⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
