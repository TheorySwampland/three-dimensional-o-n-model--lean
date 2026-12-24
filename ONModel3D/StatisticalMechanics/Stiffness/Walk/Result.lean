module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Arrive
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Moment
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The estimates for the paths, and the moments and the energy of the marked potential,
in every ordered phase whose two colours have the same positive mean,
continuity/variable.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Retain (HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The potential of a source is the difference of the potentials of its two parts. -/
theorem bulk_parts (β : ℝ) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : Compact.bulk β E R Q g x σ =
      Compact.bulk β E R Q (fun y => max (g y) 0) x σ -
        Compact.bulk β E R Q (fun y => max (-g y) 0) x σ := by
  have h : g = fun y => max (g y) 0 + (-1) * max (-g y) 0 := funext fun y => by
    rcases le_total 0 (g y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have h1 := potential_add β 0 (amplitude E.p σ) R Q (fun y => max (g y) 0)
    (fun y => (-1) * max (-g y) 0) x
  rw [potential_const_mul, ← h] at h1
  refine h1.trans ?_
  rw [neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- The energy of the potential of every bounded source. -/
theorem energy_of_power (hβ : 0 ≤ β) (h : PowerEnergy β E ν) (hm : Compact.Moments β E ν) :
    Compact.Energy β E ν := by
  intro L
  obtain ⟨C, hC⟩ := h L 2 le_rfl
  refine ⟨4 * C, fun R hR Q g hg F => ?_⟩
  let p (y : Site) := max (g y) 0
  let q (y : Site) := max (-g y) 0
  have hp : Compact.Source L R Q p := ⟨hg.inside, fun y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hg.bound y)) zero_le_one⟩
  have hq : Compact.Source L R Q q := ⟨hg.inside, fun y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hg.bound y)) zero_le_one⟩
  let D (f : Site → ℝ) (e : LatticeBond) (σ : SpinConfiguration N) : ℝ :=
    Compact.conductance β E e σ * (Compact.bulk β E R Q f (target e) σ -
      Compact.bulk β E R Q f e.1 σ) ^ 2
  have hc0 (e : LatticeBond) (σ : SpinConfiguration N) : 0 ≤ Compact.conductance β E e σ := by
    change 0 ≤ Retain.conductance β E σ e
    rw [conductance_eq]
    exact add_nonneg (rate_nonneg hβ E _ _ σ) (rate_nonneg hβ E _ _ σ)
  have hpos {f : Site → ℝ} (hf : Compact.Source L R Q f) (h0 : ∀ y, 0 ≤ f y) :
      ∑ e ∈ F, ∫ σ, D f e σ ∂ν.toMeasure ≤ C * R := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => integral_congr_ae
      (.of_forall fun σ => ?_))) (hC R hR Q f hf h0 F)
    have hb (x : Site) : 0 ≤ Compact.bulk β E R Q f x σ :=
      potential_nonneg hβ le_rfl (amplitude_nonneg' _ _) (fun y _ => h0 y) R x
    simp only [D]
    rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_one, abs_of_nonneg (hb _),
      abs_of_nonneg (hb _)]
  have hint {f : Site → ℝ} (hf : Compact.Source L R Q f) (e : LatticeBond) :
      Integrable (D f e) ν.toMeasure := by
    have hL (x : Site) : MemLp (Compact.bulk β E R Q f x) 2 ν.toMeasure := by
      obtain ⟨_, hx⟩ := hm L 2
      obtain ⟨h1, h2, _⟩ := hx R hR Q f hf x
      refine (memLp_two_iff_integrable_sq h1).mpr (h2.congr (.of_forall fun σ => ?_))
      exact sq_abs _
    have hbd (σ : SpinConfiguration N) : ‖Compact.conductance β E e σ‖ ≤ β * 2 := by
      rw [Real.norm_of_nonneg (hc0 e σ)]
      have h1 (x : Site) := height_nonneg hβ le_rfl (amplitude_nonneg' E.p σ) x
      have h2 (x : Site) := height_nonneg hβ le_rfl (amplitude_nonneg' E.q σ) x
      have h3 (x : Site) : height β 0 (amplitude E.p σ) x ≤ 1 := height_le_one β 0 (Local.axisP E) σ x
      have h4 (x : Site) : height β 0 (amplitude E.q σ) x ≤ 1 := height_le_one β 0 (Local.axisQ E) σ x
      refine mul_le_mul_of_nonneg_left ?_ hβ
      have h5 := (mul_le_of_le_one_left (h1 (target e)) (h4 e.1)).trans (h3 (target e))
      have h6 := (mul_le_of_le_one_left (h1 e.1) (h4 (target e))).trans (h3 e.1)
      linarith
    exact ((hL (target e)).sub (hL e.1)).integrable_sq.bdd_mul
      (measurable_conductance hβ E e).aestronglyMeasurable (.of_forall hbd)
  have hle (e : LatticeBond) : ∫ σ, D g e σ ∂ν.toMeasure ≤
      2 * ∫ σ, D p e σ ∂ν.toMeasure + 2 * ∫ σ, D q e σ ∂ν.toMeasure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hp e).const_mul 2) ((hint hq e).const_mul 2)]
    refine integral_mono (hint hg e) (((hint hp e).const_mul 2).add ((hint hq e).const_mul 2))
      fun σ => ?_
    simp only [D]
    rw [bulk_parts β E R Q g (target e), bulk_parts β E R Q g e.1]
    set a := Compact.bulk β E R Q (fun y => max (g y) 0) (target e) σ
    set b := Compact.bulk β E R Q (fun y => max (-g y) 0) (target e) σ
    set c := Compact.bulk β E R Q (fun y => max (g y) 0) e.1 σ
    set d := Compact.bulk β E R Q (fun y => max (-g y) 0) e.1 σ
    have h1 : (a - b - (c - d)) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - d) ^ 2 := by
      nlinarith [sq_nonneg ((a - c) + (b - d))]
    have h2 := mul_le_mul_of_nonneg_left h1 (hc0 e σ)
    refine h2.trans (le_of_eq ?_)
    ring
  have h1 := hpos hp fun y => le_max_right _ _
  have h2 := hpos hq fun y => le_max_right _ _
  refine (Finset.sum_le_sum fun e _ => hle e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- The estimates for the paths and the potential at the threshold of a retained set. -/
theorem hasPotentialBounds (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) : HasPotentialBounds β E ν t where
  moments := moments hβ hν ha ht
  energy := energy_of_power hβ.le (powerEnergy hβ hν ha ht) (moments hβ hν ha ht)
  power := powerEnergy hβ hν ha ht
  arrives := arrives hβ hν ha ht

/-- All small thresholds have a retained set and the estimates for the potential. -/
theorem exists_potentialBounds (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ →
      HasRetainedSet β E ν t ∧ HasPotentialBounds β E ν t := by
  obtain ⟨t₀, h0, h⟩ := Retain.exists_retained hβ hν ha
  exact ⟨t₀, h0, fun t ht htt => ⟨h t ht htt, hasPotentialBounds hβ hν ha (h t ht htt)⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
