module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Mode

/-!
# A neutral vector of dimension two

The kernel gives the three components of a vector at one point against any
magnetic word. It has a radial vector of energy two, moves with the
magnetic points, and changes sign under a reflection of its own axis. Its
flux vanishes through every test which is locally constant at the spins.
The kernel extends to every square-integrable function outside a ball.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Multiple.Expansion (Mode)
open Stress.Shear.Positive (outside)
open Stress.Shear.Net.Window (Exterior mass unitTest unit_apply unit_compact unit_support unplace
  exterior_inner interior_of_valid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}


/-- One component at a point, read against a magnetic word. -/
abbrev VectorKernel : Type := Fin 3 → (n : ℕ) → (Fin n → Fin 2) → Point 2 → Config 2 n → ℝ

/-- The point of the vector and those of the spins are distinct. -/
@[expose] def Free (z : Point 2) (y : Config 2 n) : Prop :=
  Function.Injective y ∧ ∀ k, y k ≠ z

/-- Reflection of one coordinate. -/
@[expose] def flip (j : Fin 3) (x : Point 2) : Point 2 := Function.update x j (-x j)

/-- A conserved vector of dimension two without charge on any magnetic word. -/
structure Neutral (K : Kernel 2) (Δ : ℝ) (D : VectorKernel) (v : Fin 3 → Magnetic K Δ) : Prop where
  energy : ∀ i, Mode (magneticExtension K) Δ 2 (v i)
  represents : ∀ i n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    (∀ k, 1 < radius (y k)) → ⟪v i,outside K Δ l y⟫ = D i n l 0 y
  translate : ∀ i n (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n), Free x y → ∀ w : Point 2,
    D i n l (x + w) (fun k => y k + w) = D i n l x y
  scale : ∀ i n (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n), Free x y → ∀ t : ℝ, 0 < t →
    D i n l (t • x) (t • y) = t ^ (-(2 + n * Δ)) * D i n l x y
  mirror : ∀ i j n (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n), Free x y →
    D i n l (flip j x) (flip j ∘ y) = (if i = j then -1 else 1) * D i n l x y
  continuous : ∀ i n (l : Fin n → Fin 2),
    ContinuousOn (fun p : Point 2 × Config 2 n => D i n l p.1 p.2) {p | Free p.1 p.2}
  charge : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y → ∀ ξ : RealTest,
    HasCompactSupport ⇑ξ → (∀ k, ∀ᶠ x in 𝓝 (y k), fderiv ℝ ⇑ξ x = 0) →
      ∑ i, ∫ x, fderiv ℝ ⇑ξ x (Pi.single i 1) * D i n l x y = 0

/-- The value of a component at x on a function outside the ball. -/
@[expose] def reading (K : Kernel 2) (hm : HasProducts μ) (Δ : ℝ) (v : Magnetic K Δ) (x : Point 2)
    (r : Spacing) (F : outerSpace hm Δ x r) : ℝ :=
  (r.val ^ 2)⁻¹ * ⟪v,image K hm Δ x r F⟫

theorem reading_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) (v : Magnetic K Δ)
    (x : Point 2) (r : Spacing) (F : outerSpace hm Δ x r) :
    |reading K hm Δ v x r F| ≤ (r.val ^ 2)⁻¹ * (‖v‖ * ‖F‖) := by
  rw [reading, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (image_norm hν hS h hm x r F) (norm_nonneg _))) (by positivity)

private theorem integral_move (F : Config 2 n → ℝ) (r : Spacing) (x : Point 2) :
    (∫ y, F y) = r.val ^ (3 * n) * ∫ y : Config 2 n, F (fun k => r.val • y k + x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 n) = 3 * n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3 * n
    rw [Module.finrank_pi_fintype]
    simp [Point, Nat.mul_comm]
  have he : (fun y : Config 2 n => F (fun k => r.val • y k + x)) =
      fun y => (fun u : Config 2 n => F (u + fun _ => x)) (r.val • y) := rfl
  rw [he, Measure.integral_comp_smul_of_nonneg volume (fun u : Config 2 n => F (u + fun _ => x))
      r.val (hR := r.property.le), integral_add_right_eq_self F (fun _ => x), hd, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ r.property.ne')]

/-- On separated windows the reading is the integral of the kernel. -/
theorem reading_apart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) {D : VectorKernel}
    {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v) (i : Fin 3) {x : Point 2} {r : Spacing}
    {a : Block} (ha : Within {y | r.val < Critical.Interaction.radius (y - x)} a)
    (hd : Pairwise fun j k => Disjoint (tsupport ⇑(a.f j)) (tsupport ⇑(a.f k)))
    (F : outerSpace hm Δ x r) (hF : (F : Space μ) = raw hm a) :
    reading K hm Δ (v i) x r F = ∫ y : Config 2 a.n, mass a.f y * D i a.n a.l x y := by
  have hr : 0 < r.val := r.property
  let c := a.map (unitTest Δ r x)
  let g : Fin a.n → RealTest := fun k => unitTest Δ r x (a.f k)
  have hs (k) (u : Point 2) (hu : u ∈ tsupport ⇑(c.f k)) : r.val • u + x ∈ tsupport ⇑(a.f k) :=
    unit_support Δ r x (a.f k) hu
  have hc : Exterior c := by
    refine ⟨fun k => unit_compact Δ r x (ha k).1, fun k u hu => ?_, fun j k hjk => ?_⟩
    · have he := (ha k).2 (hs k u hu)
      change r.val < Critical.Interaction.radius (r.val • u + x - x) at he
      rw [add_sub_cancel_right, Stress.Geometry.interaction_radius,
        Stress.Geometry.radius_smul hr.le] at he
      exact (lt_mul_iff_one_lt_right hr).mp he
    · exact Set.disjoint_left.mpr fun u hj hk => Set.disjoint_left.mp (hd hjk) (hs j u hj) (hs k u hk)
  have hFb : (F : Space μ) = reflected hm Δ x r ⟨c.invert Δ, interior_of_valid (hc.valid Δ)⟩ := by
    rw [hF, reflected, Block.invert_twice hc.good Δ, unplace]
  rw [reading, image_single hν hS h hm x r F _ hFb,
    exterior_inner (magneticExtension_conformal hν hS h) (v i) hc,
    integral_move (fun y : Config 2 a.n => mass a.f y * D i a.n a.l x y) r x]
  change (r.val ^ 2)⁻¹ * (∫ y : Config 2 a.n, mass g y * ⟪v i,outside K Δ a.l y⟫) = _
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hmass : mass g y = ((r.val ^ (Δ - 3)) ^ a.n)⁻¹ * mass a.f (fun k => r.val • y k + x) := by
    change ∏ k, unitTest Δ r x (a.f k) (y k) = _
    simp only [unit_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow]
    rfl
  dsimp only
  by_cases h0 : mass a.f (fun k => r.val • y k + x) = 0
  · rw [hmass, h0]
    simp
  have hy (k) : y k ∈ tsupport ⇑(c.f k) := by
    have hne : mass g y ≠ 0 := by
      rw [hmass]
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos hr _).ne')) h0
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hne k (Finset.mem_univ k))
  have hinj : Function.Injective y := fun j k hjk => by
    by_contra hne
    exact Set.disjoint_left.mp (hc.separate hne) (hy j) (hjk ▸ hy k)
  have hout (k) := hc.outer k (y k) (hy k)
  have hfree : Free (0 : Point 2) y := ⟨hinj, fun k h0 => by
    have := hout k
    rw [h0] at this
    norm_num [radius] at this⟩
  have hfree' : Free (r.val • (0 : Point 2)) (r.val • y) := by
    refine ⟨fun j k hjk => hinj (smul_right_injective _ hr.ne' hjk), fun k hk => hfree.2 k ?_⟩
    exact smul_right_injective _ hr.ne' hk
  have hval : D i a.n a.l x (fun k => r.val • y k + x) =
      r.val ^ (-(2 + a.n * Δ)) * D i a.n a.l 0 y := by
    have h₁ := hD.translate i a.n a.l _ _ hfree' x
    rw [smul_zero, zero_add] at h₁
    have h₂ := hD.scale i a.n a.l 0 y hfree r.val hr
    rw [smul_zero] at h₂
    exact h₁.trans h₂
  rw [hD.represents i a.n a.l y hinj hout, hmass, hval]
  have hp : (r.val ^ 2)⁻¹ * ((r.val ^ (Δ - 3)) ^ a.n)⁻¹ =
      r.val ^ (3 * a.n) * r.val ^ (-(2 + a.n * Δ)) := by
    rw [← Real.rpow_natCast r.val 2, ← Real.rpow_natCast r.val (3 * a.n),
      ← Real.rpow_mul_natCast hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  linear_combination (mass a.f (fun k => r.val • y k + x) * D i a.n a.l 0 y) * hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
