module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Space

/-! Position rank at the small and large tangential thresholds, allowing a fixed exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

variable [Fintype ι] {H : Finset ι}

open scoped Classical in
def exposed (x : ι → Site) (Y V : ℝ) : Finset ι := univ.filter (Exposed x Y V)

omit [DecidableEq ι] in
theorem mem_exposed : i ∈ exposed x Y V ↔ Exposed x Y V i := by
  simp [exposed]

theorem rank_of_earn {U : Finset ι} {b : ℝ} (hn : ∀ i ∉ E, |(x i 0:ℝ)| ≤ V)
    (he : ∀ i ∈ U, Earn (edges x E V) i b) :
    (Fintype.card ι:ℝ) - #E + #U * b ≤ level x V := by
  let f (i : ι) : ℝ := if i ∈ U then b else 0
  have h (i : ι) : Earn (edges x E V) i (f i) := by
    by_cases h : i ∈ U
    · simp only [f,ite_eq_left h]; exact he i h
    simp only [f,ite_eq_right h]; exact earn_zero _ _
  have hs := aggregate edges_zero h
  have hf : ∑ i, f i = #U * b := by simp [f]
  rw [hf] at hs
  have hm := Nat.cast_le (α := ℝ) |>.mpr (space hn)
  have hc : (#Eᶜ:ℝ) + #E = Fintype.card ι := by exact_mod_cast card_compl_add_card E
  push_cast at hm
  linarith

theorem small_rank (hn : ∀ i ∉ E, |(x i 0:ℝ)| ≤ Y)
    (hp : ∀ i ∉ H, Paired x Y i) :
    2 * (Fintype.card ι:ℝ) - 2 * #E - #H ≤ level x Y := by
  have h₀ (i) (hi : i ∈ (E ∪ H)ᶜ) : Earn (edges x E Y) i 1 := by
    simp only [mem_compl,mem_union,not_or] at hi
    exact (hp i hi.2).base fun j _ hj => edges_hit hi.1 hj
  have hh := rank_of_earn hn h₀
  have ha : (#(E ∪ H)ᶜ:ℝ) + #(E ∪ H) = Fintype.card ι := by
    exact_mod_cast card_compl_add_card (E ∪ H)
  have hb : (#(E ∪ H):ℝ) ≤ #E + (#H:ℝ) := by exact_mod_cast card_union_le E H
  linarith

theorem large_rank (hy : Y ≤ V) (hn : ∀ i ∉ E, |(x i 0:ℝ)| ≤ Y)
    (hp : ∀ i ∉ H, Paired x Y i) :
    (Fintype.card ι:ℝ) - #E + ((Fintype.card ι:ℝ) - #E - #H - #(exposed x Y V)) * (7/6) ≤
      level x V := by
  let T := exposed x Y V
  have h₀ (i) (hi : i ∈ (E ∪ H ∪ T)ᶜ) : Earn (edges x E V) i (7/6) := by
    simp only [mem_compl,mem_union,not_or] at hi
    exact (hp i hi.1.2).more hy (mt mem_exposed.mpr hi.2)
      fun j _ hj => edges_hit hi.1.1 hj
  have hh := rank_of_earn (fun i hi => (hn i hi).trans hy) h₀
  have ha : (#(E ∪ H ∪ T)ᶜ:ℝ) + #(E ∪ H ∪ T) = Fintype.card ι := by
    exact_mod_cast card_compl_add_card (E ∪ H ∪ T)
  have hb : (#(E ∪ H ∪ T):ℝ) ≤ (#E:ℝ) + #H + (#T:ℝ) := by
    exact_mod_cast (card_union_le (E ∪ H) T).trans (Nat.add_le_add_right (card_union_le E H) _)
  change _ - _ + (_ - _ - _ - (#T:ℝ)) * _ ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
