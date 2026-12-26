module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Clear

/-! Successive regeneration of a bounded moment in separated strips. Three strips suffice
for groups defined by the side of the mirror and the two tangential coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Source (gain)

/-- Maximum displacement in one use of the spacing lemma. -/
def travel (d v K : ℕ) : ℕ := 4 * (2 * v * (d * K + 1)) * K^2

theorem step_le_travel {q d : ℕ} (hq : q ≤ 2 * v * (d * K + 1)) :
    4 * q * K^2 ≤ travel d v K := by
  unfold travel
  gcongr

theorem repeat_rate (K l : ℕ) {E M : ℝ} (hM : 0 ≤ M) (he : E ≤ M) :
    (1 + 2 * K) * E + 2 * K * ((1 + 4 * K)^l * M) ≤ (1 + 4 * K)^(l+1) * M := by
  have h₁ : (1:ℝ) ≤ (1 + 4 * K)^l := one_le_pow₀ (by simp)
  have h₂ : E ≤ (1 + 4 * K)^l * M := he.trans (le_mul_of_one_le_left hM h₁)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) le_rfl).trans_eq (by ring)

/-- Any number of strip tests. The initial gap pays for the movements made in previous
tests. Once there are no tests left, the hypothesis `Stable` applies. -/
theorem Stable.strips {s : ℕ} {M : ℝ} {L : List (Finset ι)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hn : IsFace n) (hv : 0 < v)
    (hK : 0 < K) (hg : 0 < g) (hM : 0 ≤ M) (hs : travel #D v K ≤ s)
    (he : (gain * s / g) ^ K ≤ M)
    (hX : Reads D x r X B)
    (h : Stable ν D x X i n v (M * ∏ j ∈ D, B j))
    (hc : Clear D x i n v L)
    (hL : ∀ U ∈ L, i ∈ U ∧ Strip x D U r (g + 4 * s * L.length)) :
    |moment ν D X| ≤ ((1 + 4 * K)^L.length * M) * ∏ j ∈ D, B j := by
  induction L generalizing x X with
  | nil => simpa using h.bound hc
  | cons U L ih =>
    obtain ⟨hi,hU⟩ := hL U (List.mem_cons_self)
    obtain ⟨q,hq,hq',hmove⟩ := hc.spacing hi hn hv K
    have hq₀ := (step_le_travel hq').trans hs
    have hrate : (gain * ((4 * q * K^2 : ℕ) : ℝ) / g) ^ K ≤ M := by
      have h₁ : 0 < gain := by norm_num [gain]
      exact le_trans (by gcongr) he
    rw [List.length_cons]
    refine ((hU.reduce (Nat.le_add_right _ _)).bound hr hX hq hK hg
      (A := (1 + 4 * K)^L.length * M) (by positivity) fun l hl => ?_).trans
      (mul_le_mul_of_nonneg_right (repeat_rate K L.length hM hrate) hX.prod_nonneg)
    refine ih (hX.translate U _) (h.translate U _) (hmove l hl) fun V hV => ?_
    obtain ⟨hiV,hV'⟩ := hL V (List.mem_cons_of_mem U hV)
    have hz : step q l • ray ∈ Table.Smooth.box s :=
      Cumulant.Model.mem_box.2 fun c =>
        (Cumulant.Model.mem_box.1 (node_mem hl) c).trans (Int.ofNat_le.2 hq₀)
    refine ⟨hiV, hV'.relocate ?_ U hz⟩
    rw [List.length_cons, Nat.mul_succ]
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
