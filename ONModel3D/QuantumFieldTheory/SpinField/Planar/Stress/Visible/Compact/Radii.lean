module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical

/-!
# Independent physical radii in the mixed estimate

Once the enlarged limiting cubes have a strict gap, all moving lattice
representatives are admissible eventually. The cut cost per insertion
is independent of all physical radii and their ratios.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Construction Construction.WallGate
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {a : ℕ → Spacing} {x : ℕ → Fin m → Site} {y : Config 2 m} {q : ℕ → Fin m → ℕ}
    {X : ℕ → Fin m → Observable} {r M : Fin m → ℝ} {L C : ℝ}

theorem eventually_apartAt (hsep : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j))
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y))
    (hq : ∀ i, Tendsto (fun j => (a j).val * (q j i : ℝ)) atTop (𝓝 (r i))) :
    ∀ᶠ j in atTop, ApartAt (x j) (q j) := by
  have he : ∀ᶠ j in atTop, ∀ i k, i ≠ k →
      10 * ((q j i : ℝ) + q j k) < dist (x j i) (x j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hik : i = k
    · exact .of_forall fun _ h => (h hik).elim
    have ht := (((hq i).add (hq k)).const_mul 10).eventually_lt
      ((tendsto_pi_nhds.mp hx i).dist (tendsto_pi_nhds.mp hx k)) (hsep hik)
    filter_upwards [ht] with j hj _
    apply (mul_lt_mul_iff_right₀ (a j).property).mp
    rw [mul_left_comm, mul_add]
    exact hj.trans_le (dist_position_le (a j) _ _)
  exact he.mono fun _ hj _ _ hik => hj _ _ hik

/-- The product estimate requires no convergence hypothesis on the readings. -/
theorem ProductControl.eventually (hc : ProductControl ν C) (hC : 0 < C)
    (ha : Vanishing a) (hr : ∀ i, 0 < r i)
    (hsep : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j))
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y))
    (hq : ∀ i, Tendsto (fun j => (a j).val * (q j i : ℝ)) atTop (𝓝 (r i)))
    (hb : ∀ᶠ j in atTop, ∀ i, IsBoundedObservable (X j i))
    (hs : ∀ᶠ j in atTop, ∀ i, DependsOn (X j i) (box (q j i) : Set Site))
    (hp : ∀ᶠ j in atTop, ∀ i, prediction (X j i) (q j i) ≤ M i) :
    ∀ᶠ j in atTop, |Transfer.productWord ν (X j) (x j)| ≤ C ^ m * ∏ i, M i := by
  have hl : ∀ᶠ j in atTop, ∀ i, 2 ≤ q j i :=
    eventually_all.mpr fun i => (tendsto_radius_steps ha (hr i) (hq i)).eventually_ge_atTop _
  filter_upwards [hl, eventually_apartAt hsep hx hq, hb, hs, hp] with j hj hx' h₁ h₂ h₃
  exact (hc hj hx' h₁ h₂).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) (fun i _ => h₃ i))
    (pow_nonneg hC.le _))

theorem ProductControl.limit (hc : ProductControl ν C) (hC : 0 < C)
    (ha : Vanishing a) (hr : ∀ i, 0 < r i)
    (hsep : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j))
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y))
    (hq : ∀ i, Tendsto (fun j => (a j).val * (q j i : ℝ)) atTop (𝓝 (r i)))
    (hb : ∀ᶠ j in atTop, ∀ i, IsBoundedObservable (X j i))
    (hs : ∀ᶠ j in atTop, ∀ i, DependsOn (X j i) (box (q j i) : Set Site))
    (hp : ∀ᶠ j in atTop, ∀ i, prediction (X j i) (q j i) ≤ M i)
    (hL : Tendsto (fun j => Transfer.productWord ν (X j) (x j)) atTop (𝓝 L)) :
    |L| ≤ C ^ m * ∏ i, M i :=
  le_of_tendsto hL.abs (hc.eventually hC ha hr hsep hx hq hb hs hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
