module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Kelvin
import Mathlib.MeasureTheory.Integral.Pi

/-! Inverted unit bumps stay outside the sphere and concentrate at
the inverted insertion points. The Kelvin change of variables gives
their limiting masses in the original field unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump

open Critical Filter MeasureTheory Metric QFTInfra.Foundation Stress
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Stress.Insertion.Radial (Word inv_radius radius_smooth)
open Stress.Geometry (radius_pos)
open scoped Topology

def exterior (Δ : ℝ) (w : Word) (n : ℕ) (i : Fin w.length) : RealTest :=
  kelvin Δ (test w n i)

theorem test_good (w : Word) (n : ℕ) (i : Fin w.length) : UniqueCFT.Kelvin.Good (test w n i) :=
  ⟨(test_valid w n).compact i, fun h => ((test_valid w n).inside i 0 h).1 rfl⟩

theorem exterior_nonneg (Δ : ℝ) (w : Word) (n : ℕ) (i : Fin w.length) (y : Point 2) :
    0 ≤ exterior Δ w n i y := by
  rw [exterior, kelvin_acts Δ _ (test_good w n i)]
  exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ((test_unit w n i).nonneg _)

theorem exterior_compact (Δ : ℝ) (w : Word) (n : ℕ) (i : Fin w.length) :
    HasCompactSupport ⇑(exterior Δ w n i) :=
  ((kelvin_acts Δ).good (test_good w n i)).1

theorem exterior_support (Δ : ℝ) (w : Word) (n : ℕ) (i : Fin w.length) :
    tsupport ⇑(exterior Δ w n i) ⊆ {y : Point 2 | 1 < radius y} := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (kelvin_acts Δ).support (test_good w n i) hy
  obtain ⟨h₀, h₁⟩ := (test_valid w n).inside i x hx
  change 1 < radius (QFTInfra.CFT.inversion x)
  rw [inv_radius h₀]
  exact (one_lt_inv₀ (radius_pos h₀)).mpr h₁

theorem eventually_exterior_support (Δ : ℝ) (w : Word) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i, tsupport ⇑(exterior Δ w n i) ⊆ closedBall (w.outer i) δ := by
  have near (i : Fin w.length) : ∀ᶠ x in 𝓝 (w.point i),
      UniqueCFT.Kelvin.inv x ∈ ball (w.outer i) δ :=
    (UniqueCFT.Kelvin.inv_smooth (w.nonzero i)).continuousAt.eventually (ball_mem_nhds _ hδ)
  choose d hd hs using fun i => Metric.nhds_basis_closedBall.mem_iff.mp (near i)
  filter_upwards [eventually_all.mpr fun i => (width_limit w).eventually (gt_mem_nhds (hd i))]
    with n hn i y hy
  obtain ⟨x, hx, rfl⟩ := (kelvin_acts Δ).support (test_good w n i) hy
  exact ball_subset_closedBall (hs i (closedBall_subset_closedBall (hn i).le (test_support w n i hx)))

theorem kelvin_mass (Δ : ℝ) {f : RealTest} (hf : UniqueCFT.Kelvin.Good f) :
    (∫ y, kelvin Δ f y) = ∫ x, f x * radius x ^ (2 * -Δ) := by
  have h := (kelvin_acts Δ).integrate_pull (fun _ : Config 2 1 => 1) (fun _ => f) (fun _ => hf)
  simp only [FirstZero.Ball.integrate, FirstZero.Ball.pull, FirstZero.Ball.weight,
    Fin.prod_univ_one, mul_one, one_mul, Function.comp_apply] at h
  have reduce (F : Point 2 → ℝ) : (∫ x : Config 2 1, F (x 0)) = ∫ x, F x := by
    simpa only [Fin.prod_univ_one] using integral_fin_nat_prod_volume_eq_prod (fun _ : Fin 1 => F)
  rw [reduce, reduce (fun x => Critical.Interaction.radius x ^ (2 * -Δ) * f x)] at h
  refine h.trans (integral_congr_ae (.of_forall fun x => ?_))
  change Critical.Interaction.radius x ^ (2 * -Δ) * f x = f x * radius x ^ (2 * -Δ)
  rw [Stress.Geometry.interaction_radius, mul_comm]

theorem mass_limit (Δ : ℝ) (w : Word) (i : Fin w.length) :
    Tendsto (fun n => ∫ y, exterior Δ w n i y) atTop
      (𝓝 (radius (w.outer i) ^ (2 * Δ))) := by
  let F (x : Point 2) := radius x ^ (2 * -Δ)
  have hc {x : Point 2} (hx : x ≠ 0) : ContinuousAt F x :=
    (radius_smooth hx).continuousAt.rpow_const (Or.inl (radius_pos hx).ne')
  have hm (n : ℕ) : (∫ y, exterior Δ w n i y) = ∫ x, test w n i x • F x :=
    kelvin_mass Δ (test_good w n i)
  have he : radius (w.outer i) ^ (2 * Δ) = F (w.point i) := by
    unfold F
    rw [Word.outer, Function.comp_apply, inv_radius (w.nonzero i),
      Real.inv_rpow (radius_pos (w.nonzero i)).le, mul_neg, Real.rpow_neg (radius_pos (w.nonzero i)).le]
  simp_rw [hm]
  rw [he]
  refine integral_tendsto (width_limit w)
    (fun n => (test w n i).continuous.integrable_of_hasCompactSupport ((test_valid w n).compact i))
    (fun n => (test_unit w n i).mass) (fun n => (test_unit w n i).nonneg)
    (fun n => (test_unit w n i).support) (hc (w.nonzero i)) fun n => ?_
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_)
    ((test_valid w n).compact i).smul_right
  intro x hx
  have hx' := tsupport_smul_subset_left (⇑(test w n i)) F hx
  exact (test w n i).continuous.continuousAt.smul (hc ((test_valid w n).inside i x hx').1)

theorem product_mass_limit (Δ : ℝ) (w : Word) :
    Tendsto (fun n => ∏ i, ∫ y, exterior Δ w n i y) atTop (𝓝 ((w.scale Δ)⁻¹)) := by
  rw [← w.scale_outer Δ]
  exact tendsto_finsetProd Finset.univ fun i _ => mass_limit Δ w i

theorem mass_bounded (Δ : ℝ) (w : Word) :
    ∃ M > (0 : ℝ), ∀ n i, (∫ y, exterior Δ w n i y) ≤ M := by
  have h (i : Fin w.length) : BddAbove (Set.range fun n => ∫ y, exterior Δ w n i y) :=
    (Metric.isBounded_range_of_tendsto _ (mass_limit Δ w i)).bddAbove
  choose M hM using h
  obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun n i =>
    ((hM i ⟨n, rfl⟩).trans (hC ⟨i, rfl⟩)).trans (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump
end
