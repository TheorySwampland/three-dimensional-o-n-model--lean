module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Physical separation and lattice boxes

A compact set of distinct configurations supplies one admissible
physical radius. The rounded box radius diverges on every vanishing
mesh while its physical size converges to this same positive number.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem dist_position_le (b : Spacing) (x y : Site) :
    dist (position b x) (position b y) ≤ b.val * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg b.property.le (norm_nonneg _))]
  intro i
  have hi := norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub] at hi
  rw [Pi.sub_apply, position, position, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos b.property]
  exact mul_le_mul_of_nonneg_left hi b.property.le

variable {n : ℕ} {ρ : ℝ} {a : ℕ → Spacing}

theorem exists_apart_radius {L : Set (Config 2 n)} (hL : IsCompact L)
    (hi : ∀ y ∈ L, Function.Injective y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b : Spacing, ∀ x : Fin n → Site,
      position b ∘ x ∈ L → Apart x ⌊ρ * b.val⁻¹⌋₊ := by
  by_cases hE : L.Nonempty
  case neg => exact ⟨1, one_pos, fun _ _ h => (hE ⟨_, h⟩).elim⟩
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i ≠ j → ∀ y ∈ L, 16 * t < dist (y i) (y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    obtain ⟨z, hz, hmin⟩ := hL.exists_isMinOn hE
      (((continuous_apply i).dist (continuous_apply j)).continuousOn)
    have hd : 0 < dist (z i) (z j) := dist_pos.mpr ((hi z hz).ne hij)
    have hm : Tendsto (fun t : ℝ => 16 * t) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h0.const_mul 16
    filter_upwards [hm.eventually_lt_const hd] with t ht _ y hy
    exact ht.trans_le (hmin hy)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsep⟩ := (hp.and he).exists
  refine ⟨t, ht, fun b x hx i j hij => ?_⟩
  apply (mul_lt_mul_iff_right₀ b.property).mp
  have hfloor : b.val * (⌊t * b.val⁻¹⌋₊ : ℝ) ≤ t :=
    (le_div_iff₀' b.property).mp (by
      rw [div_eq_mul_inv]
      exact Nat.floor_le (mul_pos ht (inv_pos.mpr b.property)).le)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hfloor (by norm_num : (0 : ℝ) ≤ 16)).trans_lt
    ((hsep i j hij _ hx).trans_le (dist_position_le b _ _))

theorem floor_radius (ha : Vanishing a) (hρ : 0 < ρ) :
    Tendsto (fun k => ⌊ρ * (a k).val⁻¹⌋₊) atTop atTop ∧
      Tendsto (fun k => (a k).val * (⌊ρ * (a k).val⁻¹⌋₊ : ℝ)) atTop (𝓝 ρ) := by
  have ht : Tendsto (fun k => (a k).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun k => (a k).property⟩
  have hu := tendsto_inv_nhdsGT_zero.comp ht
  refine ⟨tendsto_nat_floor_atTop.comp (hu.const_mul_atTop hρ), ?_⟩
  simpa only [Function.comp_def, div_inv_eq_mul, mul_comm _ (a _).val] using!
    (tendsto_nat_floor_mul_div_atTop hρ.le).comp hu

theorem eventually_apart {x : ℕ → Fin n → Site} {y : Config 2 n}
    (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, Apart (x k) ⌊ρ * (a k).val⁻¹⌋₊ := by
  obtain ⟨L, hL, hm, hu⟩ := exists_compact_subset (isOpen_injective_config n) hy
  obtain ⟨t, ht, hsep⟩ := exists_apart_radius hL (fun _ h' => hu h')
  exact ⟨t, ht, (hx.eventually (mem_interior_iff_mem_nhds.mp hm)).mono fun k hk =>
    hsep (a k) (x k) hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
