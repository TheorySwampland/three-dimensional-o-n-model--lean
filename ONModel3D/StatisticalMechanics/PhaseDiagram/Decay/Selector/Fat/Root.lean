module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Marked

/-! The two roots in the reflected estimate on one circle. The other marks in
both families of tubes can be summed by insertion into the same cycle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open Tube (places mem_places)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b g : ℕ} {V W ι : Type} [Fintype V] [Fintype W]
  {q : ι → ℕ} {s : V → ι} {s' : W → ι} {r : V} {r' : W} {x x' : Cell}

def roots (r : V) (r' : W) : Finset (V ⊕ W) := {.inl r, .inr r'}

def atRoots (x x' : Cell) : V ⊕ W → Cell := Sum.elim (fun _ => x) (fun _ => mirror x')

omit [Fintype V] [Fintype W] in
theorem card_roots (r : V) (r' : W) : (roots r r').card = 2 := card_pair (by simp)

theorem paces_eq (α : ℝ) (q : ι → ℕ) (s : V → ι) (r : V) (s' : W → ι) (r' : W) :
    ∏ v ∈ univ \ roots r r', pace α q (Sum.elim s s') v = paces α q s r s' r' := by
  have h1 {A : Type} [Fintype A] [DecidableEq A] (B : Finset A) (p : A → ℝ) :
      ∏ v ∈ univ \ B, p v = ∏ v, if v ∉ B then p v else 1 := by
    simp only [← prod_filter]
    exact prod_congr (by ext v; simp) fun _ _ => rfl
  rw [h1, Fintype.prod_sum_type, paces]
  have h2 {A : Type} [Fintype A] [DecidableEq A] (r : A) (p : A → ℝ) :
      ∏ v ∈ univ.erase r, p v = ∏ v, if v ≠ r then p v else 1 := by
    simp only [← prod_filter]
    exact prod_congr (by ext v; simp) fun _ _ => rfl
  rw [h2, h2]
  simp only [roots, mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    or_false, false_or]
  rfl

theorem sum_spots (s : V → ι) (r : V) (s' : W → ι) (r' : W) (q : ι → ℕ)
    (g : ℕ) (x x' : Cell) (f : (V ⊕ W → Cell) → ℝ) :
    let y : V ⊕ W → Cell := atRoots x x'
    let B := fun v => tube g (q (Sum.elim s s' v)) (y v)
    ∑ z ∈ spots g (fun v => q (s v)) r x, ∑ z' ∈ spots g (fun v => q (s' v)) r' x',
      f (Sum.elim z fun v => mirror (z' v)) = ∑ Z ∈ places B (univ \ roots r r') y, f Z := by
  intro y B
  rw [← sum_product']
  refine sum_nbij' (fun p => Sum.elim p.1 fun v => mirror (p.2 v))
    (fun Z => (fun v => Z (.inl v), fun v => mirror (Z (.inr v)))) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨z, z'⟩ hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    dsimp only at h1 h2
    refine mem_places.mpr ?_
    rintro (v | v)
    · simp only [roots, Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, Sum.inl.injEq,
        reduceCtorEq, or_false, true_and, Sum.elim_inl, not_not]
      exact ⟨fun _ => spots_tube h1 v, fun h => by rw [h, (mem_spots.mp h1).1]; rfl⟩
    · simp only [roots, Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, Sum.inr.injEq,
        reduceCtorEq, false_or, true_and, Sum.elim_inr, not_not]
      exact ⟨fun _ => spots_tube (spots_mirror h2) v, fun h => by rw [h, (mem_spots.mp h2).1]; rfl⟩
  · intro Z hZ
    refine mem_product.mpr ⟨mem_spots.mpr ⟨?_, fun v hv => ?_⟩, mem_spots.mpr ⟨?_, fun v hv => ?_⟩⟩
    · exact (mem_places.mp hZ (.inl r)).2 (by simp [roots])
    · exact (mem_places.mp hZ (.inl v)).1 (by simp [roots, hv])
    · dsimp only
      rw [(mem_places.mp hZ (.inr r')).2 (by simp [roots])]
      exact mirror_mirror _
    · have h : Z (.inr v) ∈ tube g (q (s' v)) (mirror x') :=
        (mem_places.mp hZ (.inr v)).1 (by simp [roots, hv])
      simpa only [mirror_mirror] using mirror_tube h
  · rintro ⟨z, z'⟩ _
    exact Prod.ext rfl (funext fun v => mirror_mirror _)
  · intro Z _
    funext v
    cases v
    · rfl
    · exact mirror_mirror _

omit [Fintype V] [Fintype W] in
theorem apart_join {z : V → Cell} {z' : W → Cell} (hz : ∀ v, z v ∈ half D b g)
    (hz' : ∀ v, z' v ∈ half D b g) :
    Apart (Sum.elim z fun v => mirror (z' v)) ↔ Apart z ∧ Apart z' := by
  constructor
  · intro h
    exact ⟨fun v u hv => h (.inl v) (.inl u) (by simpa using hv), apart_mirror.mp
      fun v u hv => h (.inr v) (.inr u) (by simpa using hv)⟩
  · rintro ⟨h, h'⟩ (v | v) (u | u) hv
    · exact h v u (by simpa using hv)
    · exact (gap_half (hz v) (hz' u)).1
    · rw [Tube.gap_comm]
      exact (gap_half (hz u) (hz' v)).1
    · exact apart_mirror.mpr h' v u (by simpa using hv)

/-- Sum over both families of marks at fixed roots. -/
theorem loops_le (T : Soup α H D b) (hb : b ≤ g) (h1 : ∀ i, 1 ≤ q i) (h2 : ∀ i, 2 * q i ≤ g)
    (hx : x ∈ half D b g) (hx' : x' ∈ half D b g)
    (hV : ∀ i, tube g (q i) x ⊆ half D b g) (hW : ∀ i, tube g (q i) x' ⊆ half D b g)
    {p : ℕ} (hp : Fintype.card (V ⊕ W) = p + 2) :
    loops T g q s r s' r' x x' ≤ |H (p + 2)| * side g ^ 6 *
      ((2 ^ b) ^ 2 * (insertion α ^ p * ((2 : ℕ).ascFactorial p : ℝ))) := by
  have hnt : Nontrivial (V ⊕ W) := ⟨.inl r, .inr r', by simp⟩
  let y : V ⊕ W → Cell := atRoots x x'
  let B := fun v => tube g (q (Sum.elim s s' v)) (y v)
  let A := (univ : Finset (V ⊕ W)) \ roots r r'
  have hc : A.card = p := by
    change (univ \ roots r r').card = p
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hp, card_roots]
    omega
  have hD (v) (u) (hu : u ∈ B v) : u ∈ cube D g := by
    rcases v with v | v
    · exact (mem_filter.mp (hV _ hu)).1
    · have h : mirror u ∈ tube g (q (s' v)) x' := by
        change u ∈ tube g (q (s' v)) (mirror x') at hu
        simpa only [mirror_mirror] using mirror_tube hu
      simpa only [mirror_mirror] using mirror_cube (mem_filter.mp (hW _ h)).1
  have h3 := marked_sum T (fun v => h1 (Sum.elim s s' v)) (fun v => h2 (Sum.elim s s' v))
    (show (Sum.inl r : V ⊕ W) ≠ .inr r' by simp) y hD
  let F := fun Z => if Apart Z then (∏ v ∈ A, pace α q (Sum.elim s s') v) *
    circle (T.mass g (V ⊕ W)) Z else 0
  have h4 : loops T g q s r s' r' x x' = ∑ Z ∈ places B A y, F Z := by
    refine Eq.trans ?_ (sum_spots s r s' r' q g x x' F)
    rw [loops]
    refine sum_congr rfl fun z hz => sum_congr rfl fun z' hz' => ?_
    dsimp only [F, A]
    rw [paces_eq, apart_join (fun v => hV _ (spots_tube hz v)) (fun v => hW _ (spots_tube hz' v))]
    split_ifs <;> rfl
  refine h4.le.trans (h3.trans ?_)
  change |H (Fintype.card (V ⊕ W))| * side g ^ 6 *
    (near g x (mirror x') ^ 2 * (insertion α ^ A.card * ((2 : ℕ).ascFactorial A.card : ℝ))) ≤ _
  rw [hp, hc]
  have h5 : 0 ≤ insertion α := by
    have := Real.log_pos one_lt_two
    have := T.pos
    unfold insertion
    positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (near_nonneg _ _ _) (near_half hb hx hx') 2) (by positivity)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
