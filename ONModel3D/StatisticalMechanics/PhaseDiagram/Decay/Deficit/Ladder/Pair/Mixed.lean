module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Step

/-! A mixed remainder uniform over the entries at any two fixed orders. It contains a
small gain even if the extra signal alone is large. The noise and the quadratic drift use
the full replies, including the replies to the extra signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record sign)

namespace Pair

variable {J : Type} [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

theorem full_noise {ρ m σ : ℝ} (hρ : ρ = m + σ) (M Mu Mv N Nu : Series J ℝ) :
    noiseTerm p ρ M (Mu+Mv) N Nu - (-(const σ * corrected p M N) -
      cut p (slope σ M Mv) * corrected p M N) =
    additive p m M N Nu - cut p (slope m M Mu) * corrected p M N := by
  rw [noiseTerm, hρ, slope_add, cut_add, map_add, additive]
  ring

end Pair

namespace Walk

variable {A : ℝ}

/-- At a fixed pair of orders, the constant is independent of the number of observations,
the sites, and the gains of the individual reports. -/
theorem mixedTable_le (hA : 1 ≤ A) (r s : ℕ) :
    ∃ C, 0 < C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {v : Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ v →
        (∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω) → (∀ ω, |T.raw k ξ ω| ≤ g) → g ≤ 1 →
        (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) → T.mass k.val ξ ≠ 0 →
        T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
        ∀ (x : Fin r → V) (y : Fin s → V),
          |T.mixedTable Q k ξ ⟨r,x⟩ ⟨s,y⟩ v| ≤
            C * (g * (g + T.mean k.val ξ (fun ω => |v ω|))^2 * (1 + T.wide k.val ξ fun _ => 1)) := by
  obtain ⟨C,hC,h⟩ := double_observe (J := Fin r ⊕ Fin s) Table.Partition.Pure Pair.pure_hereditary hA
  refine ⟨C,hC, fun {Ω V} _ {μ K} T {Q v g} k ξ hv hs hg hg1 hQ hQA hm hm' hd x y => ?_⟩
  let a : Entry V := ⟨r,x⟩
  let b : Entry V := ⟨s,y⟩
  let f : Fin r ⊕ Fin s → Ω → ℝ := slots Q a b
  let E := T.mean k.val ξ
  let M := moments E (fun _ => 1) f
  let N := moments (T.wide k.val ξ) (fun _ => 1) f
  let Mu := moments E (T.raw k ξ) f
  let Mv := moments E v f
  let Nu := moments (T.wide k.val ξ) (T.raw k ξ) f
  have hf : ∀ i, Tame μ (f i) := tame_slots a b hQ
  have hfA (i : Fin r ⊕ Fin s) (ω : Ω) : |f i ω| ≤ A := by
    rcases i with i | i <;> exact hQA _ _
  have h1 := h T k ξ (T.tame_raw k ξ) hv hs (fun _ => rfl) hg hg1 hf hfA hm hm' hd
  have h2 : T.drift k ξ = E (T.raw k ξ) + E v := by
    rw [drift, show T.signal k ξ = fun ω => T.raw k ξ ω + v ω from funext hs]
    exact ratio_add (T.density_integrable k.val ξ) (T.tame_raw k ξ) hv _
  have h3 : moments E (T.signal k ξ) f = Mu + Mv := by
    rw [show T.signal k ξ = fun ω => T.raw k ξ ω + v ω from funext hs]
    exact moments_add (T.density_integrable k.val ξ) (T.tame_raw k ξ) hv hf _
  have h4 : T.heatSeries Q k ξ a b =
      noiseTerm Table.Partition.Pure (T.drift k ξ) M (Mu+Mv) N Nu := by
    rw [← h3]; rfl
  have h5 : T.replySeries Q k ξ a b (T.signal k ξ) =
      slope (T.drift k ξ) M (Mu+Mv) := by rw [← h3]; rfl
  have h6 : T.pairSeries Q k ξ a b = corrected Table.Partition.Pure M N := rfl
  have h7 : T.replySeries Q k ξ a b v = slope (E v) M Mv := rfl
  rw [← T.mixedSeries_univ k ξ a b hQ]
  refine (abs_le_ell _ _).trans ?_
  rw [mixedSeries, Pair.subtract_noise, h4, h5, h6, h7, Pair.full_noise _ h2]
  exact h1

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
