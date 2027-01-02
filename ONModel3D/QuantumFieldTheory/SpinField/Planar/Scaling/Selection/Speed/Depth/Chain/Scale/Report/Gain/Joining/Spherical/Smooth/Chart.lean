module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Section
public import NonzeroQFT.RegularityAnalytic
import Mathlib.Tactic.Linarith

/-! Use the finite set of ordered cuts as linear coordinates and take one radius and bound for all section disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})
    (hk : Conformal K Δ)

open Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift DistinctAxisProjections)
variable {n : ℕ} {i : Fin 3} {e : Equiv.Perm (Fin n)} {k : Fin n} {x : Config 2 n}

variable (hm : Collision.HasProducts Q) (hp : PlanePositive Q) (c : Fin n → Fin 2)

open Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (cutIncrementEquiv cutIncrementEquiv_update analyticAt_of_cutIncrementEquiv
   analyticAt_of_bounded_coordinate_sections)

private theorem small {r : ℝ} (hr : 0 ≤ r) (u : (Fin 3 × Fin n) → ℝ)
    (p : Fin 3 × Fin n) (hu : ‖u‖ ≤ r) : ‖Function.update u p 0‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun q => ?_
  by_cases h : q = p
  · rw [h,Function.update_self,norm_zero]
    exact hr
  rw [Function.update_of_ne h]
  exact (norm_le_pi_norm u q).trans hu

include hr hs hk hm hp in
theorem ordered (hx : DistinctAxisProjections x) : AnalyticAt ℝ (K n c) x := by
  obtain ⟨rank,ho⟩ := hx.exists_rank
  have hex (p : Fin 3 × Fin n) := extension hr hs hk hm hp c hx.injective (ho p.1) p.2
  choose δ B hδ hB using hex
  have hε (p : Fin 3 × Fin n) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ p :=
    (eventually_lt_nhds (hδ p)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,he'⟩ := (hpos.and (eventually_all.mpr hε)).exists
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  let chart (u : (Fin 3 × Fin n) → ℝ) := x + cutIncrementEquiv rank u
  have hc : Continuous chart := continuous_const.add (cutIncrementEquiv rank).continuous
  have hc₀ : chart 0 = x := by simp [chart]
  have hn : ∀ᶠ y in 𝓝 (chart 0), Function.Injective y ∧ ∀ p : Fin 3 × Fin n,
      SuffixExtension K c p.1 (rank p.1) p.2 (δ p) (B p) y := by
    rw [hc₀]
    exact Eventually.and ((isOpen_injective_config n).mem_nhds hx.injective)
      (eventually_all.mpr hB)
  obtain ⟨s,hs',hmap⟩ := nhds_basis_closedBall.mem_iff.mp ((hc.tendsto 0).eventually hn)
  let r := min s (ε/2)
  have hR : 0 < r := lt_min hs' (half_pos he)
  have hR' (p) : 2*r < δ p := by
    have hh : r ≤ ε/2 := min_le_right _ _
    linarith only [hh,he' p]
  have H (u : (Fin 3 × Fin n) → ℝ) (hu : ‖u‖ ≤ r) :=
    hmap (show u ∈ closedBall 0 s from mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hu.trans (min_le_left _ _)))
  apply analyticAt_of_cutIncrementEquiv rank
  refine analyticAt_of_bounded_coordinate_sections hR (le_max_left 0 M) ?_ ?_
  · refine (hs n c).comp hc.continuousOn fun u hu => ?_
    exact (H u (by simpa only [mem_closedBall,dist_zero_right] using hu)).1
  intro p u hu
  obtain ⟨G,hG,hb,ht⟩ := (H _ (small hR.le u p hu)).2 p
  have hd (z : ℂ) (hz : z ∈ ball 0 (2*r)) : -δ p < z.re := by
    linarith only [mem_ball_zero_iff.mp hz,hR' p,(abs_le.mp (Complex.abs_re_le_norm z)).1]
  refine ⟨G,hG.mono hd,fun z hz => (hb z (hd z hz)).trans
    ((hM (Set.mem_range_self p)).trans (le_max_right _ _)),fun t ht' => ?_⟩
  have hdt : -δ p < t := by linarith only [hR,hR' p,(abs_le.mp ht').1]
  exact (ht t hdt).trans (congrArg (fun y => (K n c y : ℂ))
    (cutIncrementEquiv_update rank x p u t).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
