module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Total
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Order

/-! The sum of the paths through all marks in all orders and all allowed places is the number
of the orders within the scales times the path through the label alone, the second formula of
lemma four of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space chain shuffle sided tours)
open scoped Classical ENNReal Topology

variable {V ι : Type} [Fintype V] [LinearOrder ι] {h : ℕ} {s : V → ι} {r : V}

/-- The paths through all marks which avoid each other, with the label at a given point. -/
def full (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (x₀ : Cell) (F F' : Space → ℝ≥0∞) (y : Space) :
    ℝ≥0∞ := ∑ A ∈ (univ.erase r).powerset, ∑ l ∈ tours A.card A,
  ∑ l' ∈ tours (univ.erase r \ A).card (univ.erase r \ A), both g q s r x₀ F F' l l' y

/-- The number of the orders. -/
def orders (r : V) : ℕ := ∑ A ∈ (univ.erase r).powerset, (tours A.card A).card *
  (tours (univ.erase r \ A).card (univ.erase r \ A)).card

theorem halves {A : Finset V} (hA : A ∈ (univ.erase r).powerset) {l l' : List V}
    (hl : l ∈ tours A.card A)
    (hl' : l' ∈ tours (univ.erase r \ A).card (univ.erase r \ A)) :
    Halves r l l' ∧ 1 + l.length + l'.length = Fintype.card V := by
  obtain ⟨h1, h2⟩ := (mem_tours_iff rfl).mp hl
  obtain ⟨h3, h4⟩ := (mem_tours_iff rfl).mp hl'
  have hAS := mem_powerset.mp hA
  refine ⟨⟨List.nodup_append.mpr ⟨h1, h3, fun a ha b hb hab => ?_⟩, fun v => ?_⟩, ?_⟩
  · subst hab
    exact (mem_sdiff.mp ((h4 a).mp hb)).2 ((h2 a).mp ha)
  · rw [List.mem_append, h2, h4, Finset.mem_sdiff, mem_erase]
    constructor
    · rintro (h | h)
      exacts [(mem_erase.mp (hAS h)).1, h.1.1]
    · intro h
      by_cases hv : v ∈ A
      exacts [.inl hv, .inr ⟨⟨h, mem_univ v⟩, hv⟩]
  · rw [(Mass.mem_tours rfl hl).1, (Mass.mem_tours rfl hl').1, card_sdiff_of_subset hAS,
      card_erase_of_mem (mem_univ r), card_univ]
    have h5 := card_le_card hAS
    rw [card_erase_of_mem (mem_univ r), card_univ] at h5
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega

omit [LinearOrder ι] in
/-- The integral over the place of the label. -/
theorem sum_passage {g : ℕ} {q : ι → ℕ} {x₀ : Cell} {F F' : Space → ℝ≥0∞} (hF : Measurable F)
    (hF' : Measurable F') : (∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then
      (∏ v ∈ univ.erase r, rate q s v) * ∑ l ∈ tours (Fintype.card V) univ,
        passage g F F' (l.map z) else 0) =
      ∫⁻ y, ENNReal.ofReal (bump g x₀ y) * full g q s r x₀ F F' y := by
  have hcard : Fintype.card V = (univ.erase r : Finset V).card + 1 := by
    rw [card_erase_of_mem (mem_univ r), card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hm (l l' : List V) (z : V → Cell) : Measurable fun y => ENNReal.ofReal (bump g x₀ y) *
      (relay g F (l.map z) y * relay g F' (l'.map z) y) :=
    (measurable_bump g x₀).mul ((measurable_relay hF g _).mul (measurable_relay hF' g _))
  have hb (l l' : List V) : Measurable (both g q s r x₀ F F' l l') := by
    refine Finset.measurable_fun_sum _ fun z _ => ?_
    by_cases hz : Apart z
    · simp only [hz, ite_true]
      exact ((measurable_relay hF g _).mul (measurable_relay hF' g _)).const_mul _
    · simp only [hz, ite_false]
      exact measurable_const
  have hb' (l l' : List V) : Measurable fun y => ENNReal.ofReal (bump g x₀ y) *
      both g q s r x₀ F F' l l' y := (measurable_bump g x₀).mul (hb l l')
  have h1 (l l' : List V) : ∫⁻ y, ENNReal.ofReal (bump g x₀ y) * both g q s r x₀ F F' l l' y =
      ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then (∏ v ∈ univ.erase r, rate q s v) *
        passage g F F' ((l.reverse ++ r :: l').map z) else 0 := by
    have h2 (z : V → Cell) : Measurable fun y => ENNReal.ofReal (bump g x₀ y) *
        (if Apart z then (∏ v ∈ univ.erase r, rate q s v) *
          (relay g F (l.map z) y * relay g F' (l'.map z) y) else 0) := by
      by_cases hz : Apart z
      · simp only [hz, ite_true]
        exact (measurable_bump g x₀).mul
          (((measurable_relay hF g _).mul (measurable_relay hF' g _)).const_mul _)
      · simp [hz]
    simp only [both, mul_sum]
    rw [lintegral_finsetSum _ fun z _ => h2 z]
    refine sum_congr rfl fun z hz => ?_
    by_cases ha : Apart z
    · simp only [ha, ite_true]
      rw [List.map_append, List.map_reverse, List.map_cons, passage_split hF hF',
        (mem_spots.mp hz).1, ← lintegral_const_mul _ (hm l l' z)]
      exact lintegral_congr fun y => by ring
    · simp [ha]
  have h3 (z : V → Cell) : ∑ l ∈ tours (Fintype.card V) univ, passage g F F' (l.map z) =
      ∑ A ∈ (univ.erase r).powerset, ∑ l ∈ tours A.card A,
        ∑ l' ∈ tours (univ.erase r \ A).card (univ.erase r \ A),
          passage g F F' ((l.reverse ++ r :: l').map z) := by
    have h4 := sum_split (S := univ.erase r) (notMem_erase r univ) fun l => passage g F F' (l.map z)
    rw [insert_erase (mem_univ r)] at h4
    rw [hcard, h4]
  simp only [h3, full, mul_sum]
  rw [lintegral_finsetSum _ fun A _ => Finset.measurable_fun_sum _ fun l _ =>
    Finset.measurable_fun_sum _ fun l' _ => hb' l l']
  have h5 (z : V → Cell) : (if Apart z then ∑ A ∈ (univ.erase r).powerset, ∑ l ∈ tours A.card A,
      ∑ l' ∈ tours (univ.erase r \ A).card (univ.erase r \ A), (∏ v ∈ univ.erase r, rate q s v) *
        passage g F F' ((l.reverse ++ r :: l').map z) else 0) =
      ∑ A ∈ (univ.erase r).powerset, ∑ l ∈ tours A.card A,
        ∑ l' ∈ tours (univ.erase r \ A).card (univ.erase r \ A), if Apart z then
          (∏ v ∈ univ.erase r, rate q s v) * passage g F F' ((l.reverse ++ r :: l').map z) else 0 := by
    split_ifs <;> simp
  simp only [h5]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [lintegral_finsetSum _ fun l _ => Finset.measurable_fun_sum _ fun l' _ =>
    hb' l l', sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [lintegral_finsetSum _ fun l' _ => hb' l l', sum_comm]
  exact sum_congr rfl fun l' _ => (h1 l l').symm

/-- The paths with the avoided cells and the free chains. -/
theorem full_le (t : Label ι h) : full t.g t.q s r t.x₀ t.F t.F' t.y ≤ total t s (univ.erase r) := by
  refine sum_le_sum fun A hA => ?_
  rw [shuffle, shuffle, sum_mul_sum]
  exact sum_le_sum fun l hl => sum_le_sum fun l' hl' =>
    both_le t.fine t.measurable.1 t.measurable.2 (halves hA hl hl').1 _

theorem full_ge (t : Label ι h) {M M' e η : ℝ≥0∞} (hM : ∀ u, t.F u ≤ M) (hM' : ∀ u, t.F' u ≤ M')
    (hup : ∀ i y, ∫⁻ u, core_kernel t.g t.q t.x₀ i y u ≤ 1 + e)
    (hη : ∀ v, ∀ E : Finset Cell, E.card ≤ Fintype.card V → ∀ y, rate t.q s v *
      ∫⁻ u in hole t.g (t.q (s v)) t.x₀ E, ENNReal.ofReal (‖y - u‖⁻¹) ≤ η) :
    total t s (univ.erase r) ≤ full t.g t.q s r t.x₀ t.F t.F' t.y + orders r *
      (2 * Fintype.card V * (η * ((1 + e) ^ (2 * Fintype.card V) * (M * M')))) := by
  rw [orders, Nat.cast_sum, sum_mul, full, ← sum_add_distrib]
  refine sum_le_sum fun A hA => ?_
  rw [shuffle, shuffle, sum_mul_sum]
  refine (sum_le_sum fun l hl => sum_le_sum fun l' hl' => both_ge t.fine t.measurable.1 t.measurable.2
    hM hM' hup hη (halves hA hl hl').1 (halves hA hl hl').2.le _).trans_eq ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
