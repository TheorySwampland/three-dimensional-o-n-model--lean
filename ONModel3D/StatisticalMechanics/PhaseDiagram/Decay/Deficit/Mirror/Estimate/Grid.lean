module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Insert

/-! Ordinary and selected estimates in each fixed grid under the common setup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

theorem card_fine (h : ∀ t ∈ F, Sum.inl t ∈ D) : #F ≤ #D := by
  rw [← card_map (Function.Embedding.inl (β := Fin n))]
  exact card_le_card (by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_map.1 ha
    exact h t ht)

theorem card_coarse (h : ∀ t ∈ S, Sum.inr t ∈ D) : #S ≤ #D := by
  rw [← card_map (Function.Embedding.inr (α := Fin f))]
  exact card_le_card (by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_map.1 ha
    exact h t ht)

theorem plain_grid (hs : Setup i j ν R g W #D l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (r : Fin n → Fin B) (ξ : Tag f n → Site) :
    |Resample.slice A i j ν R K W r D ξ| ≤ value (P*cost b C L) (R/W:ℝ) s ε η #D := by
  have hn : 1 ≤ (l:ℝ) := by exact_mod_cast hs.size
  have hb := zero_le_one.trans h.shift.one_le
  have h₁ := Test.charge_nonneg i j ν R l W C (double i j ν R * (R/W:ℝ)^(1+η)) hb s ε #D
  have h₂ := (le_mul_of_one_le_left h₁ (one_le_pow₀ hn (n := 10))).trans (hs.charge hb ε)
  rw [value,mul_assoc]
  exact (Test.ordinary hs.scales h he hs.joint r
    (show 2*#D ≤ l by have := hs.large.trans hs.le; omega) ξ).trans
    (pow_le_pow_left₀ h₁ (h₂.trans (le_mul_of_one_le_left (h₁.trans h₂) hp.one)) _)

theorem pair_grid (hs : Setup i j ν R g W #D l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (ho : 1 ≤ o) (hK : 2*o ≤ K) (hu : room K b ≤ u) (hc : c ≠ 0)
    (hy : 0 < Y) (hY : Y ≤ 24*u) (r : Fin n → Fin B)
    (hne : S.Nonempty) (hS : ∀ t ∈ S, Vacant A D ξ c u (.inr t)) :
    |Resample.slice A i j ν R K W r D ξ| ≤ value (P*cost b C L) (R/W:ℝ) s ε η #D *
      discount (R/W:ℝ) Y o #S #D := by
  have hb := zero_le_one.trans h.shift.one_le
  have hd (t) (ht : t ∈ S) := (hS t ht).inside
  have hu₁ : 1 ≤ u := by unfold room at hu; omega
  have hw := hs.scales.w_one
  let t := hne.choose
  have hg : g ≤ W := (h.layers.depth (r t)).1.trans (h.layers.depth _).2
  have hr := hs.gap
  have hW : W ≤ gap W u := Nat.le_mul_of_pos_right W hu₁
  refine le_trans ?_ (hs.signed_value hb hp.one hy.le ε o #S)
  refine pair_selected hs.scales h he hs.hr hs.joint hs.signed hs.levels hs.size hs.large hs.le
    (by omega) hd hne ho hK (.inl ⟨c,rfl⟩) (room_size hu W) (hw.trans hW) (by omega)
    (L := lower W ξ c) (V := upper W ξ c) ?_ (bonus_nonneg (by positivity) hy.le hp.one _ _ _ _)
    (hs.pair_bonus hp h hu₁ hy hY r hne (card_coarse hd))
  exact fun _ hz hv => coarse_clear h hw hu hc (by omega) hS (coarse_base hz hv)

theorem high_grid (hs : Setup i j ν R g W #D l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (hk : 1 ≤ k) (hx : Source.gain * b ≤ (R/W:ℝ)^ε)
    (ht : ∀ t ∈ F, Sum.inl t ∈ D) (hne : F.Nonempty) (ho : ∀ t ∈ F, t ∉ A.T)
    {v : Normal} (hv : Forward v)
    (hc : ∀ z ∈ fineBases A K W r ξ D F, Base A K W r D ξ z →
      Clear (single n (S := F)) (Box.ends D) (singles n F)
        (rear A r z) v (center z v) (center z v) (fun t => A.w (A.l t)) ⌊(W:ℝ)/(l:ℝ)^20⌋₊) :
    |Resample.slice A i j ν R K W r D ξ| ≤ value (P*cost b C L) (R/W:ℝ) s ε η #D *
      discount (R/W:ℝ) ((R/W:ℝ)^ε) k #F #D := by
  have hb := zero_le_one.trans h.shift.one_le
  have h₁ := hs.signed_value hb hp.one (by positivity : 0 ≤ (R/W:ℝ)^ε) ε k #F
  refine le_trans ?_ h₁
  by_cases hc₀ : ∀ t ∈ F, A.c t ≠ 1
  · refine single_selected hs.scales h he hs.hr hs.joint hs.signed hs.levels hs.size
      hs.large hs.le (by have := hs.gap; omega) ht hne ho hk hv.face ?_ ?_
      (bonus_nonneg (by positivity) (by positivity) hp.one _ _ _ _)
      (hs.single_bonus hp h he ho hc₀ hne (card_fine ht))
    · exact fun _ hh => single_size hs.scales h he (ho _ hh) (hc₀ _ hh) hx
    · exact fun _ hz hh => hc _ hz (fine_base hz hh)
  · push Not at hc₀
    obtain ⟨t,hh,hc₀⟩ := hc₀
    rw [single_zero h hk (ht t hh) (ho t hh) hc₀,abs_zero]
    exact mul_nonneg (bonus_nonneg (by positivity) (by positivity) hp.one _ _ _ _)
      (pow_nonneg (Test.charge_nonneg _ _ _ _ _ _ _ _ hb _ _ _) _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
