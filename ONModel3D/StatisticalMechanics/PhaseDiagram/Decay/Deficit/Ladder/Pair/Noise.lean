module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Rise

/-! The heat of a pair as the rising row and the low-order insertions. The denominator is
kept explicit, since the noise on the tree is the centered report, rather than the posterior
update multiplier. See positive/companion.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series MeasureTheory
open Report (Record)

namespace Pair

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- The insertions left after the derivative in a new left slot has been taken. -/
def adjustment (σ : ℝ) (B D : Series (I ⊕ J) ℝ) : Series (I ⊕ J) ℝ :=
  const σ + (grade true 1 D + grade true 2 D + grade true 3 B + low false B)

/-- Algebraic heat identity for a signal equal to the first slot times the gain, plus a drift.
In the wider law the signal only contains the first term. -/
theorem noise_front (M N : Series (Option (I ⊕ J)) ℝ) (Mv : Series (I ⊕ J) ℝ) (γ σ : ℝ)
    (hM : M ∅ = 1) (hv : Mv ∅ = σ) :
    let ρ := γ * lift M ∅ + σ
    let Mr := const γ * lift M + Mv
    let B := slope ρ (base M) Mr
    let D := slope σ (base M) Mv
    noiseTerm Table.Partition.Pure ρ (base M) Mr (base N) (const γ * lift N) =
      const γ * lift (corrected Front M N) -
        adjustment σ B D * corrected Table.Partition.Pure (base M) (base N) := by
  intro ρ Mr B D
  have h1 : lift (loga M) ∅ = lift M ∅ := by
    rw [lift_loga M hM, Series.mul_empty, expo_empty, one_mul]
  have h2 : B = const γ * (lift (loga M) - const (lift M ∅)) + D := by
    have h := slope_split M hM Mv γ ρ (lift M ∅)
    rw [show ρ - γ * lift M ∅ = σ by simp only [ρ]; ring] at h
    exact h
  have h3 : D ∅ = 0 := slope_empty (by rw [base_apply, map_empty, hM]) hv
  have h4 : const ρ + cut Table.Partition.Pure B - const γ * lift (cut Front (loga M)) =
      adjustment σ B D := lift_front h2 h1 h3
  have h5 := noise_split Table.Partition.Pure Front front_map M N Mr 0 γ ρ
  rw [add_zero, show corrected Table.Partition.Pure (base M) 0 = 0 from mul_zero _,
    add_zero, h4] at h5
  exact h5

end Pair

namespace Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
  {Q : V → Ω → ℝ} {k : Fin K} {ξ : Record K} {z : V} {v : Ω → ℝ} {γ : ℝ}

/-- The low insertion in a pair of rows, prior to division by the variance of the report. -/
def lowerTable (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (v : Ω → ℝ)
    (a b : Entry V) : ℝ :=
  (Pair.adjustment (T.mean k.val ξ v) (T.replySeries Q k ξ a b (T.signal k ξ))
    (T.replySeries Q k ξ a b v) * T.pairSeries Q k ξ a b) univ

theorem heatSeries_front (hQ : ∀ x, Tame μ (Q x)) (hv : Tame μ v) (hm : T.mass k.val ξ ≠ 0)
    (hs : ∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω)
    (hr : ∀ ω, T.raw k ξ ω = γ * Q z ω) (a b : Entry V) :
    T.heatSeries Q k ξ a b =
      const γ * lift (T.double Pair.Front (fun _ => 1) (frontSlots Q z a b) k.val ξ) -
      Pair.adjustment (T.mean k.val ξ v) (T.replySeries Q k ξ a b (T.signal k ξ))
        (T.replySeries Q k ξ a b v) * T.pairSeries Q k ξ a b := by
  let f := frontSlots Q z a b
  let E := T.mean k.val ξ
  let M := moments E (fun _ => 1) f
  let N := moments (T.wide k.val ξ) (fun _ => 1) f
  let Mv := moments E v (slots Q a b)
  have hf (i : Option (Joint a b)) : Tame μ (f i) := by
    cases i with
    | none => exact hQ z
    | some i => exact tame_slots a b hQ i
  have hm1 : M ∅ = 1 := (moments_empty _ _ _).trans (mean_one hm)
  have h1 : moments E (T.signal k ξ) (slots Q a b) = const γ * lift M + Mv := by
    have h := moments_linear (T.density_integrable k.val ξ) (T.mass k.val ξ) hf (Tame.const 1)
      hv γ (r := T.signal k ξ) (fun ω => (hs ω).trans (by rw [hr]; rfl))
    simp only [mul_one] at h
    exact h
  have h2 : moments (T.wide k.val ξ) (T.raw k ξ) (slots Q a b) = const γ * lift N := by
    have h := moments_linear (T.shadow_integrable k.val ξ) (T.mass k.val ξ) hf (Tame.const 1)
      (Tame.const 0) γ (r := T.raw k ξ) (fun ω => by rw [hr,add_zero]; rfl)
    have h0 : moments (T.wide k.val ξ) (fun _ => 0) (fun i => f (some i)) = 0 := by
      ext B
      simp [moments, wide, Series.zero_apply]
    simp only [mul_one] at h
    change moments (T.wide k.val ξ) (T.raw k ξ) (slots Q a b) =
      const γ * lift N + moments (T.wide k.val ξ) (fun _ => 0) (fun i => f (some i)) at h
    rwa [h0, add_zero] at h
  have h3 : T.drift k ξ = γ * lift M ∅ + E v := by
    have h := ratio_linear (T.density_integrable k.val ξ) (hQ z) hv γ (T.mass k.val ξ)
    rw [drift, show T.signal k ξ = fun ω => γ * Q z ω + v ω from funext fun ω => by rw [hs,hr]]
    rw [show M = _ from rfl, moments_lift, moments_empty]
    simp only [one_mul]
    exact h
  have h4 := Pair.noise_front M N Mv γ (E v) hm1 (moments_empty _ _ _)
  dsimp only at h4
  rw [← h3, ← h1, ← h2] at h4
  have h5 : base M = moments E (fun _ => 1) (slots Q a b) := moments_base _ _ _
  have h6 : base N = moments (T.wide k.val ξ) (fun _ => 1) (slots Q a b) := moments_base _ _ _
  rw [h5,h6] at h4
  exact h4

/-- The noise coefficient in the rising-row form of `Endpoint.climb_norm`. -/
theorem heat_eq_rise (hQ : ∀ x, Tame μ (Q x)) (hv : Tame μ v) (hm : T.mass k.val ξ ≠ 0)
    (hs : ∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω)
    (hr : ∀ ω, T.raw k ξ ω = γ * Q z ω) (a b : Entry V) :
    T.heat Q k ξ a b =
      γ / (1 - T.drift k ξ ^ 2) * T.pairTable Q k.val ξ (prepend z a) b +
        -(T.lowerTable Q k ξ v a b / (1 - T.drift k ξ ^ 2)) := by
  rw [heatSeries_univ, heatSeries_front hQ hv hm hs hr, Series.sub_apply, const_mul_apply,
    rise_pair hQ, lowerTable]
  ring

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
