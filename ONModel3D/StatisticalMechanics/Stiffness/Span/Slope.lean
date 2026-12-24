module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Colour
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Strain
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Positive
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The quadrant derivatives of the raised weights, continuity/span.md (8). They
are controlled by the weight and the portions of the neighbours of the turned
site, so they are small in the mean far from the site of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude covariance height shade swirlAt)
open Local (star profile)
open Mark (Axes)
open Retain (stretch HasPowerTail)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n r : ℕ}
  {Λ : Finset Site} {i k z w : Site}

theorem portions_le_strain (hβ : 0 < β) (hz : z ∈ move i (box (reach n))) (k : Site)
    (η : SpinConfiguration N) :
    (if z = k then 1 else 0) + rigidity β * portion β E.p (star k) z η ≤ strain β E n i k η ∧
      (if z = k then 1 else 0) + rigidity β * portion β E.q (star k) z η ≤ strain β E n i k η := by
  have h1 : (if z = k then (1:ℝ) else 0) ≤ if k ∈ move i (box (reach n)) then 1 else 0 := by
    split_ifs with h2 h3
    exacts [le_rfl, (h3 (h2 ▸ hz)).elim, zero_le_one, le_rfl]
  have p (z) := (portion_mem hβ.le E.p (star k) z η).1
  have q (z) := (portion_mem hβ.le E.q (star k) z η).1
  have h2 : portion β E.p (star k) z η + portion β E.q (star k) z η ≤ dose β E n (star k) i η :=
    Finset.single_le_sum (f := fun z => portion β E.p (star k) z η + portion β E.q (star k) z η)
      (fun z _ => add_nonneg (p z) (q z)) hz
  have hr := (rigidity_pos hβ).le
  exact ⟨add_le_add h1 (mul_le_mul_of_nonneg_left (by linarith only [h2, q z]) hr),
    add_le_add h1 (mul_le_mul_of_nonneg_left (by linarith only [h2, p z]) hr)⟩

/-- The raised weight without the one, with its quadrant derivative at a site
which it reads. -/
theorem flows_surplus (hβ : 0 < β) (hn : 1 ≤ n) (hΛ : move i (box (reach n)) ⊆ Λ)
    (hk : k ∈ neighborhood Λ) :
    ∃ D, Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k)
      (fun η => 2 * strain β E n i k η)
      (fun η => surplus β n i (raised β Λ (amplitude E.p η)) (raised β Λ (amplitude E.q η))) D := by
  have hs (z) (hz : z ∈ move i (box (reach n))) : z ∈ neighborhood Λ :=
    subset_neighborhood Λ (hΛ hz)
  have h1 (z : Site) : ∃ D, z ∈ move i (box (reach n)) →
      Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k) (strain β E n i k)
        (fun η => raised β Λ (amplitude E.p η) z) D := by
    by_cases hz : z ∈ move i (box (reach n))
    · obtain ⟨D, hD⟩ := flows_first (E := E) hβ hk (hs z hz)
      exact ⟨D, fun _ => hD.mono fun η _ _ => (portions_le_strain hβ hz k η).1⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  have h2 (z : Site) : ∃ D, z ∈ move i (box (reach n)) →
      Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k) (strain β E n i k)
        (fun η => raised β Λ (amplitude E.q η) z) D := by
    by_cases hz : z ∈ move i (box (reach n))
    · obtain ⟨D, hD⟩ := flows_second (E := E) hβ hk (hs z hz)
      exact ⟨D, fun _ => hD.mono fun η _ _ => (portions_le_strain hβ hz k η).2⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose DX hX using h1
  choose DY hY using h2
  exact (surplus_shape hn i).flows hβ (X := fun η => raised β Λ (amplitude E.p η))
    (Y := fun η => raised β Λ (amplitude E.q η)) (fun η _ _ => strain_nonneg hβ E n i k η) hX hY

/-- The raised weight only reads the region and its neighbours. -/
theorem raisedCost_swirl (hn : 1 ≤ n) (hΛ : move i (box (reach n)) ⊆ Λ) (hk : k ∉ neighborhood Λ)
    (θ : ℝ) (η : SpinConfiguration N) :
    raisedCost β E n Λ i (swirlAt E k θ η) = raisedCost β E n Λ i η := by
  have h0 (x) (hx : x ∈ (neighborhood Λ : Set Site)) : swirlAt E k θ η x = η x :=
    Function.update_of_ne (fun h : x = k => hk (h ▸ Finset.mem_coe.mp hx)) _ _
  have h1 (v : SpinSpace N) (z) (hz : z ∈ (move i (box (reach n)) : Set Site)) :
      raised β Λ (amplitude v (swirlAt E k θ η)) z = raised β Λ (amplitude v η) z := by
    have h2 := Cut.Slope.dependsOn_single β 0 Λ v (Frozen.continuous_sign z) h0
    rw [raised_eq, raised_eq]
    refine congrArg₂ (· * ·) ?_ h2
    rw [amplitude, amplitude, h0 z (subset_neighborhood Λ (hΛ hz))]
  rw [raisedCost, raisedCost, weight_eq, weight_eq,
    (surplus_shape hn i).congr (h1 E.p) (h1 E.q)]

/-- In almost every environment all coordinates and heights are positive. -/
theorem ae_inner (hpos : IsPositive β E ν) (S : Set Site) :
    ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner E S ∧ η ∈ lit β E := by
  filter_upwards [hpos, Walk.ae_shade_covered E ν] with η h1 h2
  refine ⟨fun z _ => ⟨?_, ?_⟩, h1⟩
  · have h3 := (Color.positive_of_height (Local.amplitude_nonneg E.p η z) (h1 z).1).1
    exact (h2 z).1.lt_of_ne (abs_pos.mp h3).symm
  · have h3 := (Color.positive_of_height (Local.amplitude_nonneg E.q η z) (h1 z).2).1
    exact (h2 z).2.lt_of_ne (abs_pos.mp h3).symm

/-- continuity/span.md (8). -/
theorem hasSlopes (hβ : 0 < β) (hn : 1 ≤ n) (hpos : IsPositive β E ν) (hm : HasMoments β E ν n)
    (h : HasDecay β E ν E.p) (h' : HasDecay β E ν E.q) (ht : HasPowerTail β E ν E.p)
    (ht' : HasPowerTail β E ν E.q) : HasSlopes β E ν n := by
  obtain ⟨C, c, hc, h0⟩ := exists_strain hβ hn hm h h' ht ht'
  refine ⟨C, c, hc, fun Λ i hΛ => ?_⟩
  have e0 : raisedCost β E n Λ i = fun η =>
      1 + surplus β n i (raised β Λ (amplitude E.p η)) (raised β Λ (amplitude E.q η)) :=
    funext fun η => weight_eq _ _ _ _ _
  have h1 (k : Site) : ∃ D, (k ∉ neighborhood Λ → D = 0) ∧ (k ∈ neighborhood Λ →
      Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k)
        (fun η => 2 * strain β E n i k η) (fun η => surplus β n i (raised β Λ (amplitude E.p η))
          (raised β Λ (amplitude E.q η))) D) := by
    by_cases hk : k ∈ neighborhood Λ
    · obtain ⟨D, hD⟩ := flows_surplus (E := E) hβ hn hΛ hk
      exact ⟨D, fun h => (h hk).elim, fun _ => hD⟩
    · exact ⟨0, fun _ => rfl, fun h => (hk h).elim⟩
  choose D hD using h1
  refine ⟨?_, D, fun k hk η => congrFun ((hD k).1 hk) η, fun k => ?_⟩
  · rw [e0]
    exact continuousOn_const.add
      ((hD i).2 (subset_neighborhood Λ (hΛ self_mem_window))).continuous
  by_cases hk : k ∈ neighborhood Λ
  · have hF := (hD k).2 hk
    refine ⟨hF.continuous_deriv, fun η hη => ?_, le_trans (lintegral_mono_ae ?_) (h0 i k)⟩
    · rw [e0]
      exact (hF.deriv η hη).const_add 1
    · filter_upwards [ae_inner hpos (neighborhood Λ : Set Site)] with η hη
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num))
      refine (hF.bound η hη.1 hη.2).trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg zero_le_two (strain_nonneg hβ E n i k η)))
      have h2 := (cost_sub_le hβ hn hη.2 hΛ).1.2
      rw [e0] at h2
      linarith only [h2]
  · rw [(hD k).1 hk]
    refine ⟨continuousOn_const, fun η _ => ?_, ?_⟩
    · simp only [raisedCost_swirl hn hΛ hk]
      exact hasDerivAt_const _ _
    · simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
