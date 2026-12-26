module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Bill

/-! One mixed bound covers both terms of the side factor, uniformly in the number and
positions of the coarse endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset

open MeasureTheory
open Cumulant.Count (kernel Narrow fullPrice)
open Price (short factor)

variable {N : ℕ+} {a b : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β ρ : ℝ}

theorem factor_mass (h : Setting β ν a b) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∃ B ≥ (1:ℝ), 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double a b ν) ρ C₀ R → ∀ W : ℕ, 1 ≤ W → W ≤ R →
        ∀ (ι Y : Type) [Fintype ι] [DecidableEq ι] [DecidableEq Y],
          Fintype.card ι ≤ n → ∀ (X : Finset (ι → Site)) (p : (ι → Site) → Y)
            (C : Finset ι) (o : ι → Site), Fixed X p C →
            (∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ W) →
            let u := double a b ν R * (R/W)^ρ
            mass X p (factor a b ν n W u C) ^ 2 ≤ bill B W u n (Fintype.card ι) #C := by
  classical
  obtain ⟨n₀,B,hB,h₀,hs⟩ := small_sum h hρ₀ hρ C₀
  obtain ⟨C,hC,hp⟩ := price_mass (K := 1) le_rfl
  let D := max B C
  have hD : 1 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨n₀,D,hD,h₀,fun n hn R hR hrec W hW hWR ι Y _ _ _ hd X p T o hf hx => ?_⟩
  let u := double a b ν R * (R/W)^ρ
  have hu : 0 < u := by
    have := (Growth.profile h.state h.ne).double_pos R
    unfold u
    positivity
  let d := Fintype.card ι
  let F := fun x : ι → Site => ((n:ℝ)^3488 * u)^d * fullPrice W x
  let G := short a b ν W T
  have hn₁ := h₀.trans hn
  have hn' : 1 ≤ n := by omega
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  let Z := ((D*n)^6982 * unit W u)^d * volume W^#T
  have h₁ : mass X p F ^ 2 ≤ Z := by
    have he := hp n hn' W hw ι Y hd X o p T hf (by simpa only [one_mul] using hx)
    rw [one_mul] at he
    unfold F
    rw [mass_scale _ _ _ (by positivity), mul_pow]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
      (base_le (zero_le_one.trans hw) hC (le_max_right _ _))
  have h₂ : mass X p G ^ 2 ≤ 3456 * Z := by
    by_cases ht : T.Nonempty ∧ 2 ≤ d
    · have hg : G = fun x : ι → Site => if Narrow W x then |kernel a b ν x| else 0 := by
        funext x
        simp only [G, short, ht.1, show 2 ≤ Fintype.card ι from ht.2, true_and]
      rw [hg, mass_filter, mass_abs]
      have he := hs n hn R hR hrec W hW hWR ι Y ht.2 hd
        (X.filter (Narrow W)) p T o ht.1 (hf.mono (filter_subset _ _))
        (fun x h i _ c => hx x (mem_filter.1 h).1 i c) (fun _ h => (mem_filter.1 h).2)
      exact he.trans (short_le (zero_le_one.trans hw) hB (le_max_left _ _) hn')
    · have hg : G = fun _ => 0 := by
        funext x
        exact ite_eq_right fun he => ht ⟨he.1,he.2.1⟩
      rw [hg, mass_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) ((sq_nonneg _).trans h₁)
  have he (hd₀ : d = 0) : mass X p G = 0 := by
    have hg : G = fun _ => 0 := by
      funext x
      exact ite_eq_right fun h => (show ¬ 2 ≤ d by omega) h.2.1
    rw [hg, mass_zero]
  exact (pow_le_pow_left₀ (mass_nonneg _ _ _) (mass_add X p F G) 2).trans
    (combine_le hD hn₁ he h₁ h₂)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
