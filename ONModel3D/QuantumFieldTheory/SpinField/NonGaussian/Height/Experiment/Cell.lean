module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Update

/-! At the first parent entrance all older factors are fixed.
Removing that strict prefix leaves the new child screen unchanged.
Thus one uniform inequality on the remaining graph suffices for the
whole old cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Wave Budget Bridge
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N n : ℕ} {s : Segment}
    {L M : List Segment} {I : Type} {loc : I → Site} {b x : I} {w p : List I}
    {ω : Table}

theorem chance_drop (hK : 8 ≤ K) (hs : s.u ≤ s.v)
    (hp : ∀ i ∈ p, ¬enlarged K s.v (loc b) (loc i)) :
    chance loc K A δ r k₀ k L s ω b (p ++ w) = chance loc K A δ r k₀ k L s ω b w := by
  have he : fresh loc K A δ k₀ k L s ω (p ++ w) b = fresh loc K A δ k₀ k L s ω w b :=
    Set.ext fun _ => screen_drop_parent hK hs hp
  simp only [chance,Trial.keepChance,he]

def parent (loc : I → Site) (K : ℝ) (s : Segment) (x : I) :=
  fun i => enlarged K s.v (loc x) (loc i)

def incoming (loc : I → Site) (K A δ r : ℝ) (k₀ k : ℕ) (L : List Segment)
    (s : Segment) (M : List Segment) (ω : Table) (b : I) (w : List I) :=
  weight r L (events loc K A δ k₀ k (L ++ s::M)) b w ω

theorem incoming_cut (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hK : 2 ≤ K)
    (hb : tile s.v (loc b) = tile s.v (loc x))
    (u : Entry (parent loc K s x)) (v : List I) :
    incoming loc K A δ r k₀ k L s M ω b (u.word v) =
      incoming loc K A δ r k₀ k L s M ω x (u.word []) := by
  rw [show u.word v = u.word [] ++ v by simp [Cut.word]]
  exact weight_at_arrival hK (old_order hL hk₀ hk) hb
    ⟨u.val.2,by simp [Cut.word],(enlarged_congr hb).mpr u.property.1⟩

theorem chance_cut (hK : 8 ≤ K) (hs : s.u ≤ s.v)
    (hb : tile s.v (loc b) = tile s.v (loc x))
    (u : Entry (parent loc K s x)) (v : List I) :
    chance loc K A δ r k₀ k L s ω b (u.word v) =
      chance loc K A δ r k₀ k L s ω b (u.val.2 :: v) :=
  chance_drop hK hs fun i hi h => u.property.2.1 i hi ((enlarged_congr hb).mp h)

variable {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {a : I} {T : Finset I} {R : ℝ≥0∞}

theorem cell_step (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hK : 8 ≤ K)
    (ha : ¬parent loc K s x a) (hc : ∀ b ∈ T, tile s.v (loc b) = tile s.v (loc x))
    (h : ∀ j q, Entered g 1 (parent loc K s x) j q →
      row g q j T (chance loc K A δ r k₀ k (L ++ s::M) s ω) ≤ R * row g q j T 1) :
    let W := incoming loc K A δ r k₀ k L s M ω
    row g 1 a T (fun b w => W b w * chance loc K A δ r k₀ k (L ++ s::M) s ω b w) ≤
      R * row g 1 a T W := by
  intro W
  have hp (b) (hb : b ∈ T) : parent loc K s x b :=
    (enlarged_congr (hc b hb)).mp (enlarged_self (by linarith only [hK]) _ _)
  have hs := ((hL.valid s (by simp)).lt hk₀ hk).le
  refine row_compare g zero_le_one ha T T hp _ _ _ _
    (fun u => W x (u.word [])) R ?_ ?_ h
  · intro b hb u v
    unfold W
    rw [incoming_cut hL hk₀ hk (by linarith only [hK]) (hc b hb),
      chance_cut hK hs (hc b hb)]
  · intro b hb u v
    unfold W
    simp only [Pi.one_apply,mul_one,incoming_cut hL hk₀ hk
      (by linarith only [hK] : 2 ≤ K) (hc b hb),le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
