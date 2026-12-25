module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Hole

/-! The sum of the paths through the windows of cells which do not touch each other, as one
iterated integral in which every step avoids the cells used before, decay-vanish.md, section
five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space)
open Tube (places mem_places gap)
open scoped Classical ENNReal

variable {V : Type} [Fintype V] {g : ℕ} {T : V → Finset Cell} {a : V → ℝ≥0∞}

/-- The path which avoids the cells used before. The last factor may depend on these cells. -/
def ride (g : ℕ) (T : V → Finset Cell) (a : V → ℝ≥0∞) (G : Finset Cell → Space → ℝ≥0∞) :
    List V → Finset Cell → Space → ℝ≥0∞
  | [], E => G E
  | v :: l, E => fun y => ∑ x ∈ (T v).filter (clear E), a v * ∫⁻ u, ENNReal.ofReal (bump g x u) *
      (ENNReal.ofReal (‖y - u‖⁻¹) * ride g T a G l (insert x E) u)

/-- Every cell avoids the ones before. -/
def Free : Finset Cell → List V → (V → Cell) → Prop
  | _, [], _ => True
  | E, v :: l, z => clear E (z v) ∧ Free (insert (z v) E) l z

/-- The cells used by a path. -/
def used : Finset Cell → List V → (V → Cell) → Finset Cell
  | E, [], _ => E
  | E, v :: l, z => used (insert (z v) E) l z

theorem measurable_edge (y : Space) : Measurable fun u : Space => ENNReal.ofReal (‖y - u‖⁻¹) := by
  fun_prop

theorem measurable_bump (g : ℕ) (x : Cell) : Measurable fun u => ENNReal.ofReal (bump g x u) :=
  (continuous_bump g x).measurable.ennreal_ofReal

theorem measurable_hop {F : Space → ℝ≥0∞} (hF : Measurable F) (g : ℕ) (x : Cell) :
    Measurable fun y : Space => ∫⁻ u, ENNReal.ofReal (bump g x u) *
      (ENNReal.ofReal (‖y - u‖⁻¹) * F u) := by
  have h1 := measurable_bump g x
  refine Measurable.lintegral_prod_right' (f := fun p : Space × Space => ENNReal.ofReal (bump g x p.2) *
    (ENNReal.ofReal (‖p.1 - p.2‖⁻¹) * F p.2)) ?_
  exact (h1.comp measurable_snd).mul (Measurable.mul (by fun_prop) (hF.comp measurable_snd))

theorem measurable_relay {F : Space → ℝ≥0∞} (hF : Measurable F) (g : ℕ) (l : List Cell) :
    Measurable (relay g F l) := by
  induction l with
  | nil => exact hF
  | cons x l ih => exact measurable_hop ih g x

omit [Fintype V] in
theorem measurable_ride {G : Finset Cell → Space → ℝ≥0∞} (hG : ∀ E, Measurable (G E)) (l : List V)
    (E : Finset Cell) : Measurable (ride g T a G l E) := by
  induction l generalizing E with
  | nil => exact hG E
  | cons v l ih =>
    exact Finset.measurable_fun_sum _ fun x _ => (measurable_hop (ih _) g x).const_mul _

omit [Fintype V] in
theorem free_congr {l : List V} {z z' : V → Cell} (h : ∀ v ∈ l, z v = z' v) (E : Finset Cell) :
    (Free E l z ↔ Free E l z') ∧ used E l z = used E l z' := by
  induction l generalizing E with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons v l ih =>
    have h1 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) (insert (z v) E)
    rw [Free, Free, used, used, ← h v List.mem_cons_self]
    exact ⟨and_congr_right fun _ => h1.1, h1.2⟩

/-- The sum over the places of the marks on a path, with a factor of the other marks. -/
theorem sum_ride {F : Space → ℝ≥0∞} (hF : Measurable F) {l : List V} (hl : l.Nodup) {B : Finset V}
    (hB : ∀ v ∈ l, v ∉ B) (z₀ : V → Cell) (Φ : Finset Cell → (V → Cell) → ℝ≥0∞)
    (hΦ : ∀ E z z', (∀ v, z v = z' v ∨ v ∈ l) → Φ E z = Φ E z') (E : Finset Cell) (y : Space) :
    ∑ z ∈ places T (l.toFinset ∪ B) z₀, (if Free E l z then
      (l.map a).prod * (relay g F (l.map z) y * Φ (used E l z) z) else 0) =
      ride g T a (fun E u => F u * ∑ z ∈ places T B z₀, Φ E z) l E y := by
  induction l generalizing E y with
  | nil => simp [Free, used, relay, ride, mul_sum]
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.nodup_cons.mp hl
    have hvB : v ∉ l.toFinset ∪ B := by
      rw [mem_union, List.mem_toFinset, not_or]
      exact ⟨hv, hB v List.mem_cons_self⟩
    have hΦv (E : Finset Cell) (z : V → Cell) (x : Cell) : Φ E (Function.update z v x) = Φ E z :=
      hΦ E _ _ fun u => by
        by_cases hu : u = v
        · exact .inr (hu ▸ List.mem_cons_self)
        · exact .inl (Function.update_of_ne hu _ _)
    have hB' : ∀ u ∈ l, u ∉ B := fun u hu => hB u (List.mem_cons_of_mem _ hu)
    have hagree (z : V → Cell) (x : Cell) : ∀ u ∈ l, Function.update z v x u = z u := fun u hu =>
      Function.update_of_ne (fun h : u = v => hv (h ▸ hu)) _ _
    have hstep (x : Cell) : ∑ z ∈ places T (l.toFinset ∪ B) z₀,
        (if Free E (v :: l) (Function.update z v x) then ((v :: l).map a).prod *
          (relay g F ((v :: l).map (Function.update z v x)) y *
            Φ (used E (v :: l) (Function.update z v x)) (Function.update z v x)) else 0) =
        if clear E x then a v * ∫⁻ u, ENNReal.ofReal (bump g x u) * (ENNReal.ofReal (‖y - u‖⁻¹) *
          ride g T a (fun E u => F u * ∑ z ∈ places T B z₀, Φ E z) l (insert x E) u) else 0 := by
      have h1 (z : V → Cell) : (if Free E (v :: l) (Function.update z v x) then ((v :: l).map a).prod *
          (relay g F ((v :: l).map (Function.update z v x)) y *
            Φ (used E (v :: l) (Function.update z v x)) (Function.update z v x)) else 0) =
          if clear E x then a v * ∫⁻ u, ENNReal.ofReal (bump g x u) * (ENNReal.ofReal (‖y - u‖⁻¹) *
            (if Free (insert x E) l z then (l.map a).prod *
              (relay g F (l.map z) u * Φ (used (insert x E) l z) z) else 0)) else 0 := by
        have h2 := free_congr (hagree z x) (insert x E)
        rw [Free, used, Function.update_self, h2.2, hΦv, List.map_cons, List.map_cons, List.prod_cons,
          Function.update_self, List.map_congr_left (hagree z x), relay]
        by_cases hc : clear E x
        · by_cases hf : Free (insert x E) l z
          · rw [ite_eq_left ⟨hc, h2.1.mpr hf⟩, ite_eq_left hc]
            simp only [hf, ite_true]
            have h3 : Measurable fun u => ENNReal.ofReal (bump g x u) *
                (ENNReal.ofReal (‖y - u‖⁻¹) * relay g F (l.map z) u) :=
              (measurable_bump g x).mul ((measurable_edge y).mul (measurable_relay hF g _))
            rw [mul_assoc]
            congr 1
            rw [mul_comm _ (Φ _ _), ← mul_assoc, ← lintegral_const_mul _ h3]
            exact lintegral_congr fun u => by ring
          · rw [ite_eq_right fun h => hf (h2.1.mp h.2), ite_eq_left hc]
            simp only [hf, ite_false, mul_zero, lintegral_zero]
        · rw [ite_eq_right fun h => hc h.1, ite_eq_right hc]
      simp only [h1]
      by_cases hc : clear E x
      · simp only [hc, ite_true]
        have hm (z : V → Cell) : Measurable fun u => ENNReal.ofReal (bump g x u) *
            (ENNReal.ofReal (‖y - u‖⁻¹) * (if Free (insert x E) l z then (l.map a).prod *
              (relay g F (l.map z) u * Φ (used (insert x E) l z) z) else 0)) := by
          refine (measurable_bump g x).mul ((measurable_edge y).mul ?_)
          split_ifs
          · exact ((measurable_relay hF g _).mul_const _).const_mul _
          · exact measurable_const
        rw [← mul_sum, ← lintegral_finsetSum _ fun z _ => hm z]
        congr 1
        refine lintegral_congr fun u => ?_
        rw [← ih hl hB' (fun E z z' h => hΦ E z z' fun u => (h u).imp id
          (List.mem_cons_of_mem _)) (insert x E) u, mul_sum, mul_sum]
      · simp [hc]
    rw [List.toFinset_cons, insert_union, sum_places hvB, sum_comm]
    simp only [ride]
    rw [sum_filter]
    exact sum_congr rfl fun x _ => hstep x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
