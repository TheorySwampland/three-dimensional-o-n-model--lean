module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Ride
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Order

/-! The iterated integral which avoids the cells used before is the chain of the normalized
kernels up to the potential of the missed parts, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space chain step slab sides)
open scoped Classical ENNReal

variable {V ι : Type} [Fintype V] {g n : ℕ} {q : ι → ℕ} {x₀ : Cell} {s : V → ι}

/-- The normalized kernel of the tube around a cell. -/
def core_kernel (g : ℕ) (q : ι → ℕ) (x₀ : Cell) : ι → Space → Space → ℝ≥0∞ :=
  Mass.kernel (fun i => corner g (q i) x₀) (fun i => width (q i)) fun i => length (q i)

/-- The coefficient of a mark in the tube. -/
def rate (q : ι → ℕ) (s : V → ι) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (Mass.norm (fun i => width (q i)) (fun i => length (q i)) (s v))

/-- The cells of a mark. -/
def field (g : ℕ) (q : ι → ℕ) (s : V → ι) (x₀ : Cell) (v : V) : Finset Cell := tube g (q (s v)) x₀

theorem core_eq (g : ℕ) (q : ι → ℕ) (x₀ : Cell) (i : ι) (y : Space) : core_kernel g q x₀ i y =
    (stick g (q i) x₀).indicator fun u => ENNReal.ofReal (Mass.norm (fun i => width (q i))
      (fun i => length (q i)) i) * ENNReal.ofReal (‖y - u‖⁻¹) := rfl

theorem measurableSet_hole (g p : ℕ) (x : Cell) (E : Finset Cell) : MeasurableSet (hole g p x E) := by
  have h1 : hole g p x E = stick g p x ∩ ⋂ x' ∈ tube g p x, {y | clear E x' → bump g x' y ≠ 1} := by
    ext y; simp [hole]
  rw [h1]
  refine (Mass.measurableSet_slab _ _).inter (Finset.measurableSet_biInter _ fun x' _ => ?_)
  by_cases hc : clear E x'
  · simp only [hc, true_imp_iff]
    exact (measurableSet_eq_fun (continuous_bump g x').measurable measurable_const).compl
  · simp only [hc, false_imp_iff]
    exact MeasurableSet.univ

omit [Fintype V] in
theorem kernel_ge (hg : ∀ i, 2 * q i ≤ g) (v : V) (E : Finset Cell) (y u : Space) :
    ∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v * (ENNReal.ofReal (bump g x u) *
      ENNReal.ofReal (‖y - u‖⁻¹)) ≤ core_kernel g q x₀ (s v) y u := by
  by_cases h : ∃ x ∈ (field g q s x₀ v).filter (clear E), bump g x u ≠ 0
  · obtain ⟨x, hx, h⟩ := h
    have h1 : u ∈ stick g (q (s v)) x₀ := room_stick (hg _) (mem_filter.mp hx).1 (bump_room h)
    rw [core_eq, Set.indicator_of_mem h1, ← mul_sum, ← sum_mul]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_left ?_ _).trans_eq (one_mul _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => bump_nonneg _ _ _, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sum_bump_le _ _)
  · push Not at h
    rw [sum_eq_zero fun x hx => by rw [h x hx]; simp]
    exact zero_le

omit [Fintype V] in
theorem kernel_le (v : V) (E : Finset Cell) (y u : Space) : core_kernel g q x₀ (s v) y u ≤
    (∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v * (ENNReal.ofReal (bump g x u) *
      ENNReal.ofReal (‖y - u‖⁻¹))) + rate q s v * (hole g (q (s v)) x₀ E).indicator
        (fun u => ENNReal.ofReal (‖y - u‖⁻¹)) u := by
  by_cases hu : u ∈ stick g (q (s v)) x₀
  · have h1 : core_kernel g q x₀ (s v) y u = rate q s v * ENNReal.ofReal (‖y - u‖⁻¹) := by
      rw [core_eq, Set.indicator_of_mem hu]; rfl
    rw [h1]
    by_cases hh : u ∈ hole g (q (s v)) x₀ E
    · rw [Set.indicator_of_mem hh]; exact le_add_self
    · have h2 : ∃ x ∈ tube g (q (s v)) x₀, clear E x ∧ bump g x u = 1 := by
        by_contra hn
        push Not at hn
        exact hh ⟨hu, hn⟩
      obtain ⟨x, hx, hc, hb⟩ := h2
      refine le_add_right (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le)
        (mem_filter.mpr ⟨hx, hc⟩)))
      rw [hb, ENNReal.ofReal_one, one_mul]
  · have h1 : core_kernel g q x₀ (s v) y u = 0 := by
      rw [core_eq]; exact Set.indicator_of_notMem hu _
    rw [h1]
    exact zero_le

theorem measurable_core (i : ι) (y : Space) : Measurable (core_kernel g q x₀ i y) :=
  (Measurable.const_mul (by fun_prop) _).indicator (Mass.measurableSet_slab _ _)

omit [Fintype V] in
/-- One step as an integral of a sum. -/
theorem sum_hop {v : V} {E : Finset Cell} {H : Cell → Space → ℝ≥0∞} (hH : ∀ x, Measurable (H x))
    (y : Space) : ∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v *
      ∫⁻ u, ENNReal.ofReal (bump g x u) * (ENNReal.ofReal (‖y - u‖⁻¹) * H x u) =
    ∫⁻ u, ∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v * (ENNReal.ofReal (bump g x u) *
      ENNReal.ofReal (‖y - u‖⁻¹)) * H x u := by
  have hm (x : Cell) : Measurable fun u => ENNReal.ofReal (bump g x u) *
      (ENNReal.ofReal (‖y - u‖⁻¹) * H x u) := (measurable_bump g x).mul ((measurable_edge y).mul (hH x))
  have hm' (x : Cell) : Measurable fun u => rate q s v * (ENNReal.ofReal (bump g x u) *
      ENNReal.ofReal (‖y - u‖⁻¹)) * H x u :=
    (((measurable_bump g x).mul (measurable_edge y)).const_mul _).mul (hH x)
  rw [lintegral_finsetSum _ fun x _ => hm' x]
  refine sum_congr rfl fun x _ => ?_
  rw [← lintegral_const_mul _ (hm x)]
  exact lintegral_congr fun u => by ring

theorem measurable_chain {F : Space → ℝ≥0∞} (hF : Measurable F) (l : List ι) :
    Measurable (chain volume (core_kernel g q x₀) l F) := by
  induction l with
  | nil => exact hF
  | cons i l ih =>
    have h1 : Measurable fun p : Space × Space => core_kernel g q x₀ i p.1 p.2 := by
      have h2 : (fun p : Space × Space => core_kernel g q x₀ i p.1 p.2) =
          (Prod.snd ⁻¹' stick g (q i) x₀).indicator fun p => ENNReal.ofReal (Mass.norm
            (fun i => width (q i)) (fun i => length (q i)) i) * ENNReal.ofReal (‖p.1 - p.2‖⁻¹) := by
        funext p
        rw [core_kernel, Mass.kernel]
        rfl
      rw [h2]
      exact (Measurable.const_mul (by fun_prop) _).indicator
        (measurable_snd (Mass.measurableSet_slab _ _))
    exact Measurable.lintegral_prod_right' (f := fun p : Space × Space =>
      core_kernel g q x₀ i p.1 p.2 * chain volume (core_kernel g q x₀) l F p.2)
        (h1.mul (ih.comp measurable_snd))

omit [Fintype V] in
theorem ride_le (hg : ∀ i, 2 * q i ≤ g) {G : Finset Cell → Space → ℝ≥0∞} (hG : ∀ E, Measurable (G E))
    {F : Space → ℝ≥0∞} (h : ∀ E u, G E u ≤ F u) (l : List V) (E : Finset Cell) (y : Space) :
    ride g (field g q s x₀) (rate q s) G l E y ≤ chain volume (core_kernel g q x₀) (l.map s) F y := by
  induction l generalizing E y with
  | nil => exact h E y
  | cons v l ih =>
    rw [ride]
    dsimp only
    rw [sum_hop fun x => measurable_ride hG l _]
    refine lintegral_mono fun u => ?_
    dsimp only
    refine (sum_le_sum fun x _ => mul_le_mul_right (ih (insert x E) u) _).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_left (kernel_ge hg v E y u) _

theorem chain_bound {F : Space → ℝ≥0∞} {M e : ℝ≥0∞} (hM : ∀ u, F u ≤ M)
    (hup : ∀ i y, ∫⁻ u, core_kernel g q x₀ i y u ≤ 1 + e) (l : List ι) (u : Space) :
    chain volume (core_kernel g q x₀) l F u ≤ (1 + e) ^ l.length * M := by
  induction l generalizing u with
  | nil => simpa [chain] using hM u
  | cons i l ih =>
    refine (lintegral_mono fun u' => mul_le_mul_right (ih u') _).trans ?_
    rw [lintegral_mul_const _ (measurable_core i u), List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_left (hup i u) _

theorem chain_mul {F : Space → ℝ≥0∞} (hF : Measurable F) (c : ℝ≥0∞) (l : List ι) (u : Space) :
    chain volume (core_kernel g q x₀) l (fun u => F u * c) u =
      chain volume (core_kernel g q x₀) l F u * c := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    have hm : Measurable fun u' => core_kernel g q x₀ i u u' * chain volume (core_kernel g q x₀) l F u' :=
      (measurable_core i u).mul (measurable_chain hF l)
    rw [chain, chain, step, step, ← lintegral_mul_const _ hm]
    exact lintegral_congr fun u' => by rw [ih, mul_assoc]

omit [Fintype V] in
theorem ride_ge (hg : ∀ i, 2 * q i ≤ g) {G : Finset Cell → Space → ℝ≥0∞} (hG : ∀ E, Measurable (G E))
    {F : Space → ℝ≥0∞} (hF : Measurable F) {M e η : ℝ≥0∞} (hM : ∀ u, F u ≤ M)
    (hup : ∀ i y, ∫⁻ u, core_kernel g q x₀ i y u ≤ 1 + e)
    (hη : ∀ v, ∀ E : Finset Cell, E.card ≤ n → ∀ y, rate q s v *
      ∫⁻ u in hole g (q (s v)) x₀ E, ENNReal.ofReal (‖y - u‖⁻¹) ≤ η)
    (h : ∀ E : Finset Cell, E.card ≤ n → ∀ u, F u ≤ G E u) (l : List V) (E : Finset Cell)
    (hE : E.card + l.length ≤ n) (y : Space) :
    chain volume (core_kernel g q x₀) (l.map s) F y ≤
      ride g (field g q s x₀) (rate q s) G l E y + l.length * (η * ((1 + e) ^ l.length * M)) := by
  induction l generalizing E y with
  | nil => simpa [chain, ride] using h E (by simpa using hE) y
  | cons v l ih =>
    rw [List.length_cons] at hE
    set C := chain volume (core_kernel g q x₀) (l.map s) F with hC
    have hCm : Measurable C := measurable_chain hF _
    have hCM (u : Space) : C u ≤ (1 + e) ^ l.length * M := by
      simpa using chain_bound hM hup (l.map s) u
    set err := (l.length : ℝ≥0∞) * (η * ((1 + e) ^ l.length * M)) with herr
    have hstep (x : Cell) (hx : x ∈ (field g q s x₀ v).filter (clear E)) (u : Space) :
        C u ≤ ride g (field g q s x₀) (rate q s) G l (insert x E) u + err :=
      ih (insert x E) (by have := card_insert_le x E; omega) u
    have h1 : chain volume (core_kernel g q x₀) ((v :: l).map s) F y ≤
        (∫⁻ u, ∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v * (ENNReal.ofReal (bump g x u) *
          ENNReal.ofReal (‖y - u‖⁻¹)) * ride g (field g q s x₀) (rate q s) G l (insert x E) u) +
        ((1 + e) * err + η * ((1 + e) ^ l.length * M)) := by
      have h2 (u : Space) : core_kernel g q x₀ (s v) y u * C u ≤
          (∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v * (ENNReal.ofReal (bump g x u) *
            ENNReal.ofReal (‖y - u‖⁻¹)) * ride g (field g q s x₀) (rate q s) G l (insert x E) u) +
          (core_kernel g q x₀ (s v) y u * err + rate q s v * (hole g (q (s v)) x₀ E).indicator
            (fun u => ENNReal.ofReal (‖y - u‖⁻¹)) u * ((1 + e) ^ l.length * M)) := by
        refine (mul_le_mul_left (kernel_le v E y u) _).trans ?_
        rw [add_mul, ← add_assoc]
        refine add_le_add ?_ (mul_le_mul_right (hCM u) _)
        refine le_trans ?_ (add_le_add_right (mul_le_mul_left (kernel_ge hg v E y u) err) _)
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun x hx => ?_
        rw [← mul_add]
        exact mul_le_mul_right (hstep x hx u) _
      refine (lintegral_mono h2).trans ?_
      have hm1 : Measurable fun u => ∑ x ∈ (field g q s x₀ v).filter (clear E), rate q s v *
          (ENNReal.ofReal (bump g x u) * ENNReal.ofReal (‖y - u‖⁻¹)) *
            ride g (field g q s x₀) (rate q s) G l (insert x E) u :=
        Finset.measurable_fun_sum _ fun x _ => (((measurable_bump g x).mul (measurable_edge y)).const_mul
          _).mul (measurable_ride hG l _)
      rw [lintegral_add_left hm1, lintegral_add_left ((measurable_core _ y).mul_const _),
        lintegral_mul_const _ (measurable_core _ y), lintegral_mul_const _
          (((measurable_edge y).indicator (measurableSet_hole _ _ _ _)).const_mul _),
        lintegral_const_mul _ ((measurable_edge y).indicator (measurableSet_hole _ _ _ _)),
        lintegral_indicator (measurableSet_hole _ _ _ _)]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_left (hup _ y) _)
        (mul_le_mul_left (hη v E (by omega) y) _))
    refine h1.trans ?_
    rw [ride]
    dsimp only
    rw [sum_hop fun x => measurable_ride hG l _, List.length_cons]
    refine add_le_add le_rfl ?_
    have h3 : η * ((1 + e) ^ l.length * M) ≤ η * ((1 + e) ^ (l.length + 1) * M) := by
      refine mul_le_mul_right (mul_le_mul_left ?_ _) _
      exact pow_le_pow_right₀ (le_add_right le_rfl) (Nat.le_succ _)
    calc _ ≤ l.length * (η * ((1 + e) ^ (l.length + 1) * M)) + η * ((1 + e) ^ (l.length + 1) * M) := by
          refine add_le_add (le_of_eq ?_) h3
          rw [herr, pow_succ]; ring
      _ = _ := by push_cast; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
