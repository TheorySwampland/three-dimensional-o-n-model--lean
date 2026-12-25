module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Press

/-! The sum of all paths through the marks of a label, split at the label itself, is the product
of the two chains on its sides, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space chain)
open Tube (places mem_places gap)
open scoped Classical ENNReal

variable {V ι : Type} [Fintype V] {g n : ℕ} {q : ι → ℕ} {x₀ : Cell} {s : V → ι}

omit [Fintype V] in
theorem clear_insert {E : Finset Cell} {x y : Cell} :
    clear (insert x E) y ↔ 2 ≤ gap y x ∧ clear E y := by simp [clear]

omit [Fintype V] in
theorem free_iff {l : List V} {z : V → Cell} (E : Finset Cell) : Free E l z ↔
    (∀ v ∈ l, clear E (z v)) ∧ l.Pairwise fun a b => 2 ≤ gap (z a) (z b) := by
  induction l generalizing E with
  | nil => simp [Free]
  | cons v l ih =>
    rw [Free, ih, List.pairwise_cons, List.forall_mem_cons]
    simp only [clear_insert, forall_and, Tube.gap_comm _ (z v)]
    tauto

omit [Fintype V] in
theorem free_append {l l' : List V} {z : V → Cell} (E : Finset Cell) :
    Free E (l ++ l') z ↔ Free E l z ∧ Free (used E l z) l' z := by
  induction l generalizing E with
  | nil => simp [Free, used]
  | cons v l ih => rw [List.cons_append, Free, Free, used, ih, and_assoc]

omit [Fintype V] in
/-- The marks avoid each other when every step of a path through all of them does. -/
theorem apart_iff {r : V} {l : List V} (hl : l.Nodup) (hr : ∀ v, v ∈ l ↔ v ≠ r) {z : V → Cell}
    (hz : z r = x₀) : Apart z ↔ Free {x₀} l z := by
  rw [free_iff]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, hl.pairwise_of_forall_ne fun a _ b _ hab => h a b hab⟩
    simpa [clear, hz] using h v r ((hr v).mp hv)
  · rintro ⟨h1, h2⟩
    have h3 (v : V) (hv : v ≠ r) : 2 ≤ gap (z v) (z r) := by
      simpa [clear, hz] using h1 v ((hr v).mpr hv)
    have hsymm : Std.Symm fun a b => a ≠ b → 2 ≤ gap (z a) (z b) :=
      ⟨fun a b h hba => by rw [Tube.gap_comm]; exact h hba.symm⟩
    have h4 : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → 2 ≤ gap (z a) (z b) := fun a ha b hb =>
      List.Pairwise.forall_of_forall (R := fun a b => a ≠ b → 2 ≤ gap (z a) (z b))
        (fun a _ h => absurd rfl h)
        (List.Pairwise.imp (S := fun a b => a ≠ b → 2 ≤ gap (z a) (z b)) (fun h _ => h) h2) ha hb
    intro a b hab
    by_cases ha : a = r
    · subst ha; rw [Tube.gap_comm]; exact h3 b hab.symm
    · by_cases hb : b = r
      · subst hb; exact h3 a hab
      · exact h4 a ((hr a).mpr ha) b ((hr b).mpr hb) hab

/-- The sum of the paths on both sides of the label. -/
def both (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (x₀ : Cell) (F F' : Space → ℝ≥0∞) (l l' : List V)
    (y : Space) : ℝ≥0∞ :=
  ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then (∏ v ∈ univ.erase r, rate q s v) *
    (relay g F (l.map z) y * relay g F' (l'.map z) y) else 0

/-- Lists of all marks but the label. -/
structure Halves (r : V) (l l' : List V) : Prop where
  nodup : (l ++ l').Nodup
  mem : ∀ v, v ∈ l ++ l' ↔ v ≠ r

theorem both_eq {F F' : Space → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F') {r : V}
    {l l' : List V} (h : Halves r l l') (y : Space) : both g q s r x₀ F F' l l' y =
      ride g (field g q s x₀) (rate q s) (fun E u => F u *
        ride g (field g q s x₀) (rate q s) (fun _ => F') l' E y) l {x₀} y := by
  obtain ⟨hl, hl', hd⟩ := List.nodup_append.mp h.nodup
  have hd' : ∀ v ∈ l, v ∉ l'.toFinset := fun v hv hv' => hd v hv v (List.mem_toFinset.mp hv') rfl
  have hset : (univ.erase r : Finset V) = l.toFinset ∪ l'.toFinset := by
    ext v
    rw [mem_erase, mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append, h.mem]
    simp
  let Φ (E : Finset Cell) (z : V → Cell) : ℝ≥0∞ :=
    if Free E l' z then (l'.map (rate q s)).prod * relay g F' (l'.map z) y else 0
  have h1 (E : Finset Cell) : ∑ z ∈ places (field g q s x₀) l'.toFinset (fun _ => x₀), Φ E z =
      ride g (field g q s x₀) (rate q s) (fun _ => F') l' E y := by
    have h2 := sum_ride (g := g) (T := field g q s x₀) (a := rate q s) hF' hl' (B := ∅)
      (fun _ _ => notMem_empty _) (fun _ => x₀) (fun _ _ => 1) (fun _ _ _ _ => rfl) E y
    have h3 : places (field g q s x₀) ∅ (fun _ : V => x₀) = {fun _ => x₀} := by
      ext z
      rw [mem_places, mem_singleton]
      exact ⟨fun h => funext fun v => (h v).2 (notMem_empty v), fun h v => by simp [h]⟩
    simpa [h3, Φ] using h2
  have h2 := sum_ride (g := g) (T := field g q s x₀) (a := rate q s) hF hl hd' (fun _ => x₀) Φ
    (fun E z z' hz => by
      have h3 : ∀ v ∈ l', z v = z' v := fun v hv => (hz v).resolve_right fun h' => hd v h' v hv rfl
      have h4 := free_congr h3 E
      simp only [Φ, h4.1, List.map_congr_left h3]) {x₀} y
  simp only [h1] at h2
  rw [← h2, both, spots, hset]
  refine sum_congr rfl fun z hz => ?_
  have hr : z r = x₀ := (mem_places.mp hz r).2 (by rw [← hset]; simp)
  have h3 : ∏ v ∈ l.toFinset ∪ l'.toFinset, rate q s v =
      (l.map (rate q s)).prod * (l'.map (rate q s)).prod := by
    rw [prod_union (disjoint_left.mpr fun v hv => hd' v (List.mem_toFinset.mp hv)),
      List.prod_toFinset _ hl, List.prod_toFinset _ hl']
  have h4 := (apart_iff h.nodup h.mem hr).trans (free_append {x₀})
  rw [h3]
  by_cases h5 : Free {x₀} l z
  · by_cases h6 : Free (used {x₀} l z) l' z
    · simp only [Φ, h4, h5, h6, and_self, ite_true]
      ring
    · simp only [Φ, h4, h5, h6, and_false, ite_false, ite_true, mul_zero]
  · simp only [h4, h5, false_and, ite_false]

theorem both_le (hg : ∀ i, 2 * q i ≤ g) {F F' : Space → ℝ≥0∞} (hF : Measurable F)
    (hF' : Measurable F') {r : V} {l l' : List V} (h : Halves r l l') (y : Space) :
    both g q s r x₀ F F' l l' y ≤ chain volume (core_kernel g q x₀) (l.map s) F y *
      chain volume (core_kernel g q x₀) (l'.map s) F' y := by
  rw [both_eq hF hF' h, ← chain_mul hF]
  exact ride_le hg (fun _ => hF.mul_const _) (fun E u => mul_le_mul_right
    (ride_le hg (fun _ => hF') (fun _ _ => le_rfl) l' E y) _) l _ y

theorem both_ge (hg : ∀ i, 2 * q i ≤ g) {F F' : Space → ℝ≥0∞} (hF : Measurable F)
    (hF' : Measurable F') {M M' e η : ℝ≥0∞} (hM : ∀ u, F u ≤ M) (hM' : ∀ u, F' u ≤ M')
    (hup : ∀ i y, ∫⁻ u, core_kernel g q x₀ i y u ≤ 1 + e)
    (hη : ∀ v, ∀ E : Finset Cell, E.card ≤ n → ∀ y, rate q s v *
      ∫⁻ u in hole g (q (s v)) x₀ E, ENNReal.ofReal (‖y - u‖⁻¹) ≤ η)
    {r : V} {l l' : List V} (h : Halves r l l') (hn : 1 + l.length + l'.length ≤ n) (y : Space) :
    chain volume (core_kernel g q x₀) (l.map s) F y * chain volume (core_kernel g q x₀) (l'.map s) F' y ≤
      both g q s r x₀ F F' l l' y + 2 * n * (η * ((1 + e) ^ (2 * n) * (M * M'))) := by
  set C := chain volume (core_kernel g q x₀) (l.map s) F y with hC
  set C' := chain volume (core_kernel g q x₀) (l'.map s) F' y with hC'
  set ε := (l'.length : ℝ≥0∞) * (η * ((1 + e) ^ l'.length * M')) with hε
  have hCM : C ≤ (1 + e) ^ l.length * M := by simpa using chain_bound hM hup (l.map s) y
  have hCM' : C' ≤ (1 + e) ^ l'.length * M' := by simpa using chain_bound hM' hup (l'.map s) y
  have h1 := ride_ge (n := l.length + 1) (s := s) hg (G := fun E u => F u *
    ride g (field g q s x₀) (rate q s) (fun _ => F') l' E y) (fun _ => hF.mul_const _)
    (F := fun u => F u * (C' - ε)) (hF.mul_const _) (M := M * C') (e := e) (η := η)
    (fun u => mul_le_mul' (hM u) tsub_le_self) hup (fun v E hE => hη v E (by omega))
    (fun E hE u => mul_le_mul_right (tsub_le_iff_right.mpr (ride_ge hg (fun _ => hF') hF' hM' hup hη
      (fun _ _ _ => le_rfl) l' E (by omega) y)) _) l {x₀} (by simp [add_comm]) y
  rw [chain_mul hF, ← both_eq hF hF' h] at h1
  have hp : (1 : ℝ≥0∞) ≤ 1 + e := le_add_right le_rfl
  have hle : (l.length : ℝ≥0∞) ≤ n := by exact_mod_cast (by omega : l.length ≤ n)
  have hle' : (l'.length : ℝ≥0∞) ≤ n := by exact_mod_cast (by omega : l'.length ≤ n)
  have hpow : (1 + e) ^ l.length * (1 + e) ^ l'.length ≤ (1 + e) ^ (2 * n) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hp (by omega)
  calc C * C' ≤ C * ((C' - ε) + ε) := mul_le_mul_right le_tsub_add _
    _ = C * (C' - ε) + C * ε := mul_add _ _ _
    _ ≤ (both g q s r x₀ F F' l l' y + l.length * (η * ((1 + e) ^ l.length * (M * C')))) + C * ε :=
      add_le_add_left h1 _
    _ ≤ (both g q s r x₀ F F' l l' y + n * (η * ((1 + e) ^ (2 * n) * (M * M')))) +
        n * (η * ((1 + e) ^ (2 * n) * (M * M'))) := by
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · calc _ ≤ (n : ℝ≥0∞) * (η * ((1 + e) ^ l.length * (M * ((1 + e) ^ l'.length * M')))) := by
              gcongr
          _ = n * (η * ((1 + e) ^ l.length * (1 + e) ^ l'.length * (M * M'))) := by ring
          _ ≤ _ := by gcongr
      · calc C * ε ≤ ((1 + e) ^ l.length * M) * (n * (η * ((1 + e) ^ l'.length * M'))) := by
              rw [hε]; gcongr
          _ = n * (η * ((1 + e) ^ l.length * (1 + e) ^ l'.length * (M * M'))) := by ring
          _ ≤ _ := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
