module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Growth in all directions from the two lattice prediction degrees

Use the smaller of the two fixed prediction radii and a small fraction
of the distance. The comparison is uniform in the direction. Applying it
to the three basis derivatives gives the bound needed at spin two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open Construction Construction.ContactGrid
open Construction.Response (mesh)

namespace Ward

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {P : Tower.System ν ω n E} {G : Space → Form E}
    {x y : E} {p q : ℝ}

/-- The original pair is read at arbitrary sequences of separated sites. -/
def Sampled (P : Tower.System ν ω n E) (G : Space → Form E) : Prop :=
  ∀ x y (z : Space), z ≠ 0 → ∀ i j : ℕ → Site,
    Tendsto (fun k => position (mesh (n k)) (j k - i k)) atTop (𝓝 z.ofLp) →
    Tendsto (fun k => mixed ν ((P.source x).X k) ((P.source y).X k) (i k) (j k))
      atTop (𝓝 (G z x y))

private theorem separated {j : ℕ → Site} {z : Space} {u : ℝ}
    (hn : Tendsto n atTop atTop) (hu : 0 < u) (h : 32*u < ‖z‖)
    (hj : Tendsto (fun k => position (mesh (n k)) (j k)) atTop (𝓝 z.ofLp)) :
    ∀ᶠ k in atTop, 16 * (⌊u * n k⌋₊ : ℝ) < dist (0 : Site) (j k) := by
  have hr : ‖z‖ ≤ 2 * ‖z.ofLp‖ := by
    simpa [Critical.Interaction.radius,EuclideanSpace.norm_eq] using
      Collision.Ring.radius_le_two_norm z.ofLp
  have hh := (PointSource.fraction_limit hn hu).const_mul 16
  filter_upwards [hh.eventually_lt hj.norm (by linarith)] with k hk
  apply (mul_lt_mul_iff_right₀ (mesh (n k)).property).mp
  rw [dist_zero_left, mul_left_comm _ 16, ← norm_sample_site]
  exact hk

theorem Sampled.sample_bound (h : Sampled P G) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hx : x ∈ P.space p) (hy : y ∈ P.space q) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ≠ 0, |G z x y| ≤ C * (1 + ‖z‖ ^ (-p-q)) := by
  obtain ⟨A,hA,hx'⟩ := P.mem_space.mp hx
  obtain ⟨B,hB,hy'⟩ := P.mem_space.mp hy
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hx'
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hy'
  obtain ⟨D,hD,hd⟩ := wall_of_twist P.free ht 2
  let δ := min (min a b) (1/64)
  have hδ : 0 < δ := lt_min (lt_min ha hb) (by norm_num)
  refine ⟨D * (A * B) * δ ^ (-p-q),by positivity,fun z hz => ?_⟩
  let u := δ * min 1 ‖z‖
  have hz' := norm_pos_iff.mpr hz
  have hu : 0 < u := mul_pos hδ (lt_min one_pos hz')
  have hu' : u ≤ min a b :=
    (mul_le_of_le_one_right hδ.le (min_le_left ..)).trans (min_le_left ..)
  have hs : 32 * u < ‖z‖ := by
    have he : u ≤ 1/64 * ‖z‖ :=
      mul_le_mul (min_le_right ..) (min_le_right ..) (by positivity) (by norm_num)
    linarith
  let j := fun k => meshSite (n k - 1) z.ofLp
  have hj : Tendsto (fun k => position (mesh (n k)) (j k)) atTop (𝓝 z.ofLp) :=
    ((tendsto_meshSite z.ofLp).comp (tendsto_sub_atTop_nat 1)).comp hn
  have hlim := h x y z hz (fun _ => 0) j (by simpa only [sub_zero] using hj)
  have hg := fraction_grows hn hu
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [hg.eventually hd, hg.eventually_gt_atTop 0, separated hn hu hs hj,
    ha' ⟨hu,hu'.trans (min_le_left ..)⟩, hb' ⟨hu,hu'.trans (min_le_right ..)⟩,
    (P.source x).support_fraction hu, (P.source y).support_fraction hu] with
    k hk hk' hsep h₁ h₂ h₃ h₄
  have hh := mixed_bound P.free hk' hk hsep ((P.source x).bounded k) ((P.source y).bounded k)
    (dependsOn_box_mono h₃ ((P.source x).support k))
    (dependsOn_box_mono h₄ ((P.source y).support k))
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (prediction_nonneg ..) (by positivity)) hD.le).trans ?_)
  calc
    _ = D * (A * B) * δ ^ (-p-q) * (min 1 ‖z‖) ^ (-p-q) := by
      rw [mul_assoc (D * (A * B)), ← Real.mul_rpow hδ.le (by positivity), show -p-q = -p + -q by ring,
        Real.rpow_add hu]
      unfold u
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 1 ‖z‖ with h₅|h₅
      · rw [min_eq_left h₅,Real.one_rpow]
        exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right h₅]
      exact le_add_of_nonneg_left zero_le_one

theorem Sampled.rough {L : Space → Module.End ℝ E} (h : Sampled P G)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hL : ∀ u x, L u x = ∑ i, u i • L (basis i) x)
    (hplus : ∀ i x, x ∈ P.space 3 → L (basis i) x ∈ P.space 4)
    (hx : x ∈ P.space 3) (hy : y ∈ P.space 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ∀ u : Space,
      |G z (L u x) y| ≤ C * (1 + ‖z‖ ^ (-(7:ℝ))) * ‖u‖ := by
  choose C hC hc using fun i => h.sample_bound ht hn (hplus i x hx) hy
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => (hC i).le),fun z hz u => ?_⟩
  rw [hL, map_sum,LinearMap.sum_apply,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu : |u i| ≤ ‖u‖ := by
    have he := abs_real_inner_le_norm (basis i) u
    rw [basis_unit,basis,EuclideanSpace.inner_single_left,map_one,one_mul,one_mul] at he
    exact he
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,mul_comm]
  have hi := hc i z hz
  rw [show -(4:ℝ)-3 = -7 by norm_num] at hi
  exact mul_le_mul hi hu (abs_nonneg _) ((abs_nonneg _).trans hi)

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
