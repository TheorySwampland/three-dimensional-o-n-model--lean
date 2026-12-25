module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Head

/-! The comparison of positive labels with two negative labels kept fixed at one site,
reconnect/relation.md (4). Two further labels at `x` cost no more in the presence of many
arms than in the presence of two arms, up to a constant which depends on the number of
arms only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open scoped Topology
open Product (table table_nonneg table_zero)
open Duration (Window windowed unit push push_nonneg tendsto_table unit_nonneg)
open Duration.Stable (part part_nonneg slice rayleigh_part)
open Leg (filled tendsto_window push_ne_zero)
open Threshold (BoundaryState)

section Step

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {D M : Multiset (I → ℝ)} {W f p : I → ℝ} {s : ℕ}

/-- The Rayleigh inequality of two positive labels against a fixed negative background and
`s` equal negative labels. -/
theorem rayleigh_step [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hp : 0 ≤ p) (hD : ∀ g ∈ D, 0 ≤ g) (hM : ∀ g ∈ M, 0 ≤ g) (hc : D.card = M.card + s) :
    table u v J i j (f ::ₘ p ::ₘ D) (M + Multiset.replicate (s + 2) W) *
        table u v J i j D (M + Multiset.replicate s W) ≤
      (2 ^ (s + 2) * table u v J i j (f ::ₘ D) (M + Multiset.replicate (s + 1) W)) *
        (2 ^ (s + 2) * table u v J i j (p ::ₘ D) (M + Multiset.replicate (s + 1) W)) := by
  classical
  let w : Bool ⊕ Fin (s + 2) → I → ℝ := Sum.elim (fun b => bif b then p else f) fun _ => W
  let g : Bool ⊕ Fin (s + 2) → Bool := Sum.elim (fun _ => true) fun _ => false
  let G := part u v J i j w g D M univ
  have hw (l) : 0 ≤ w l := by
    rcases l with (_ | _) | _
    exacts [hf, hp, hW]
  have h0 : 0 ≤ G := fun S => part_nonneg hij hJ hw hD hM _ S
  have hF (X : Finset Bool) (Y : Finset (Fin (s + 2))) : G (X.disjSum Y) =
      table u v J i j (D + X.val.map fun a => w (.inl a)) (M + Multiset.replicate Yᶜ.card W) := by
    have e1 : ((X.disjSum Y).filter fun l => g l = true) = X.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext l
      rcases l with l | l <;> simp [g]
    have e2 : ((univ \ X.disjSum Y).filter fun l => g l = false) =
        Yᶜ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext l
      rcases l with l | l <;> simp [g]
    simp only [G, part, e1, e2, map_val, Multiset.map_map, Function.comp_def,
      Function.Embedding.coeFn_mk]
    congr 2
    simp only [w, Sum.elim_inr]
    rw [Multiset.map_const', card_val]
  let Q : Finset (Bool ⊕ Fin (s + 2)) := univ \ {.inl false, .inl true}
  have hQ : Q = (∅ : Finset Bool).disjSum univ := by
    ext l
    rcases l with (_ | _) | l <;> simp [Q]
  have hR : Duration.Stable.Rayleigh G := rayleigh_part hij hJ hw hD hM
  have hr : slice G Q {.inl false, .inl true} (fun _ => 1) * slice G Q ∅ (fun _ => 1) ≤
      slice G Q {.inl false} (fun _ => 1) * slice G Q {.inl true} (fun _ => 1) :=
    hR (.inl false) (.inl true) (fun _ => 1) (by simp) fun _ => one_pos
  have hone (T) : slice G Q T (fun _ => 1) = ∑ S ∈ Q.powerset, G (S ∪ T) :=
    sum_congr rfl fun S _ => by rw [prod_const_one, mul_one]
  simp only [hone] at hr
  have hlow (T) (S) (hS : S ⊆ Q) : G (S ∪ T) ≤ ∑ S ∈ Q.powerset, G (S ∪ T) :=
    single_le_sum (f := fun S => G (S ∪ T)) (fun S _ => h0 _) (mem_powerset.mpr hS)
  have hup (b : Bool) : ∑ S ∈ Q.powerset, G (S ∪ {.inl b}) ≤ 2 ^ (s + 2) *
      table u v J i j (w (.inl b) ::ₘ D) (M + Multiset.replicate (s + 1) W) := by
    have ht : 0 ≤ table u v J i j (w (.inl b) ::ₘ D) (M + Multiset.replicate (s + 1) W) :=
      table_nonneg hij hJ (Multiset.forall_mem_cons.mpr ⟨hw _, hD⟩) fun q hq => by
        rcases Multiset.mem_add.mp hq with h | h
        exacts [hM q h, Multiset.eq_of_mem_replicate h ▸ hW]
    refine (sum_le_card_nsmul _ _ _ fun S hS => ?_).trans_eq (by
      rw [card_powerset, hQ, card_disjSum, card_empty, zero_add, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
    have he : S ∪ {.inl b} = ({b} : Finset Bool).disjSum S.toRight := by
      have h1 := mem_powerset.mp hS
      ext l
      rcases l with l | l
      · have : Sum.inl l ∉ S := fun h => by simpa [hQ] using h1 h
        simp [this]
      · simp
    rw [he, hF, singleton_val, Multiset.map_singleton, add_comm D, Multiset.singleton_add]
    by_cases hY : S.toRightᶜ.card = s + 1
    · rw [hY]
    · rw [table_zero hij (by
        simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
        omega)]
      exact ht
  have h1 := hlow {.inl false, .inl true} ∅ (empty_subset _)
  have e1 : (∅ : Finset (Bool ⊕ Fin (s + 2))) ∪ {.inl false, .inl true} =
      (univ : Finset Bool).disjSum ∅ := by
    ext l
    rcases l with (_ | _) | l <;> simp
  have e2 : D + (univ : Finset Bool).val.map (fun a => w (.inl a)) = f ::ₘ p ::ₘ D := by
    rw [show (univ : Finset Bool).val = {true, false} from rfl, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, add_comm, Multiset.cons_add, Multiset.singleton_add,
      Multiset.cons_swap]
    rfl
  rw [e1, hF, e2, compl_empty, card_univ, Fintype.card_fin] at h1
  let Y₀ : Finset (Fin (s + 2)) := {0, 1}
  have h2 := hlow ∅ ((∅ : Finset Bool).disjSum Y₀) (by
    rw [hQ]
    exact disjSum_mono_right _ (subset_univ _))
  have hY₀ : Y₀ᶜ.card = s := by
    rw [card_compl, card_pair (by simp), Fintype.card_fin, Nat.add_sub_cancel]
  rw [union_empty, hF, hY₀, empty_val, Multiset.map_zero, add_zero] at h2
  have hn : 0 ≤ table u v J i j D (M + Multiset.replicate s W) := table_nonneg hij hJ hD fun q hq => by
    rcases Multiset.mem_add.mp hq with h | h
    exacts [hM q h, Multiset.eq_of_mem_replicate h ▸ hW]
  have h3 := hup false
  have h4 := hup true
  rw [show w (.inl false) = f from rfl] at h3
  rw [show w (.inl true) = p from rfl] at h4
  have h5 (T) : 0 ≤ ∑ S ∈ Q.powerset, G (S ∪ T) := sum_nonneg fun S _ => h0 _
  have h6 := mul_le_mul h1 h2 hn (h5 _)
  have h7 := mul_le_mul h3 h4 (h5 _) ((h5 _).trans h3)
  exact h6.trans (hr.trans h7)

end Step

/-- The constant of the comparison with `a + 2` arms. -/
def toll : ℕ → ℝ
  | 0 => 1
  | a + 1 => toll a * (2 ^ (a + 2) * 2 ^ (a + 2)) * (2 ^ (a + 3) * 2 ^ (a + 3))

theorem toll_pos (a : ℕ) : 0 < toll a := by
  induction a with
  | zero => exact one_pos
  | succ a ih => rw [toll]; positivity

/-- `a + 2` arms and `b` labels `x` against two labels `y`. -/
def guard {A : Type} (o x : A) (a b : ℕ) : Multiset A :=
  Multiset.replicate b x + Multiset.replicate (a + 2) o

/-- The negative labels, two of them equal to `y`. -/
def guarded {A : Type} (y W : A) (c : ℕ) : Multiset A :=
  Multiset.replicate 2 y + Multiset.replicate c W

section Ladder

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {o x y W : I → ℝ}

/-- The comparison on a finite ferromagnetic graph. -/
theorem ladder [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (ho : 0 ≤ o ∧ o ≠ 0)
    (hx : 0 ≤ x ∧ x ≠ 0) (hy : 0 ≤ y ∧ y ≠ 0) (hW : 0 ≤ W ∧ W ≠ 0) (a : ℕ) :
    table u v J i j (guard o x a 2) (guarded y W (a + 2)) *
        table u v J i j (guard o x 0 0) (guarded y W 0) ≤
      toll a * table u v J i j (guard o x a 0) (guarded y W a) *
        table u v J i j (guard o x 0 2) (guarded y W 2) := by
  have hl (P M : Multiset (I → ℝ)) := tendsto_window u v J i j P M
  refine le_of_tendsto_of_tendsto ((hl _ _).mul (hl _ _)) (((hl _ _).const_mul _).mul (hl _ _)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hJ' : ∀ e, 0 ≤ (Sum.elim J fun _ : I × I => ε) e := by rintro (e | e); exacts [hJ e, hε.le]
  have hg (a b : ℕ) : ∀ g ∈ guard o x a b, 0 ≤ g ∧ g ≠ 0 := fun g h => by
    rcases Multiset.mem_add.mp h with h | h
    exacts [Multiset.eq_of_mem_replicate h ▸ hx, Multiset.eq_of_mem_replicate h ▸ ho]
  have hg' (c : ℕ) : ∀ g ∈ guarded y W c, 0 ≤ g ∧ g ≠ 0 := fun g h => by
    rcases Multiset.mem_add.mp h with h | h
    exacts [Multiset.eq_of_mem_replicate h ▸ hy, Multiset.eq_of_mem_replicate h ▸ hW]
  let F (a b : ℕ) := filled u v J i j ε (guard o x a b) (guarded y W (a + b))
  have hF (a b : ℕ) : 0 < F a b := Leg.table_pos hij hJ'
    (fun x y => ⟨Sum.inr (x, y), rfl, rfl, hε⟩) (hg a b) (hg' _) (by simp [guard, guarded]; omega)
  have hs (a b : ℕ) : F (a + 1) (b + 1) * F a b ≤
      (2 ^ (a + b + 2) * F (a + 1) b) * (2 ^ (a + b + 2) * F a (b + 1)) := by
    have h := rayleigh_step (u := Sum.elim u Prod.fst) (v := Sum.elim v Prod.snd) (W := W) (f := o)
      (p := x) (D := guard o x a b) (M := Multiset.replicate 2 y) (s := a + b) hij hJ' hW.1 ho.1 hx.1
      (fun g h => (hg a b g h).1) (fun g h => Multiset.eq_of_mem_replicate h ▸ hy.1)
      (by simp [guard]; omega)
    have e1 : x ::ₘ guard o x a b = guard o x a (b + 1) := by
      rw [guard, guard, Multiset.replicate_succ x b, Multiset.cons_add]
    have e2 (b : ℕ) : o ::ₘ guard o x a b = guard o x (a + 1) b := by
      rw [guard, guard, Multiset.replicate_succ o (a + 2), Multiset.add_cons]
    rw [e1, e2, e2] at h
    have e3 : a + 1 + (b + 1) = a + b + 2 := by omega
    have e4 : a + 1 + b = a + b + 1 := by omega
    simp only [F, e3, e4, ← add_assoc]
    exact h
  change F a 2 * F 0 0 ≤ toll a * F a 0 * F 0 2
  induction a with
  | zero => rw [toll, one_mul, mul_comm]
  | succ a ih =>
    have h1 := hs a 1
    have h2 := hs a 0
    have hp := mul_pos (hF a 1) (hF a 0)
    refine le_of_mul_le_mul_right ?_ hp
    have hc := toll_pos a
    calc F (a + 1) 2 * F 0 0 * (F a 1 * F a 0)
        = F (a + 1) (1 + 1) * F a 1 * (F a 0 * F 0 0) := by ring
      _ ≤ (2 ^ (a + 1 + 2) * F (a + 1) 1) * (2 ^ (a + 1 + 2) * F a (1 + 1)) * (F a 0 * F 0 0) :=
        mul_le_mul_of_nonneg_right h1 (mul_pos (hF _ _) (hF _ _)).le
      _ = 2 ^ (a + 3) * 2 ^ (a + 3) * (F (a + 1) (0 + 1) * F a 0) * (F a 2 * F 0 0) := by ring
      _ ≤ 2 ^ (a + 3) * 2 ^ (a + 3) * ((2 ^ (a + 0 + 2) * F (a + 1) 0) *
          (2 ^ (a + 0 + 2) * F a (0 + 1))) * (toll a * F a 0 * F 0 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) ih
          (mul_pos (hF _ _) (hF _ _)).le (by have := hF (a + 1) 0; have := hF a (0 + 1); positivity)
      _ = toll (a + 1) * F (a + 1) 0 * F 0 2 * (F a 1 * F a 0) := by rw [toll]; ring

end Ladder

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}

/-- The comparison for a boundary state, reconnect/relation.md (4) used twice. -/
theorem double_background (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hW' : W ≠ 0)
    (x y : Site) (a : ℕ) :
    windowed i j ν (guard (unit 0) (unit x) a 2) (guarded (unit y) W (a + 2)) *
        windowed i j ν (guard (unit 0) (unit x) 0 0) (guarded (unit y) W 0) ≤
      toll a * windowed i j ν (guard (unit 0) (unit x) a 0) (guarded (unit y) W a) *
        windowed i j ν (guard (unit 0) (unit x) 0 2) (guarded (unit y) W 2) := by
  have hl (P M : Multiset Window) := tendsto_table (i := i) (j := j) h P M
  have hu (x : Site) : unit x ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine le_of_tendsto_of_tendsto' ((hl _ _).mul (hl _ _))
    (((hl _ _).const_mul _).mul (hl _ _)) fun n => ?_
  have hm (w : Window) (h0 : 0 ≤ w) (h1 : w ≠ 0) :=
    And.intro (push_nonneg (dyadicProjection n) h0) (push_ne_zero (dyadicProjection n) h0 h1)
  have hr := ladder (u := Prod.fst) (v := torusTarget (dyadicProjection n)) (J := fun _ => β) hij
    (fun _ => h.pos.le) (hm _ (unit_nonneg 0) (hu 0)) (hm _ (unit_nonneg x) (hu x))
      (hm _ (unit_nonneg y) (hu y)) (hm W hW hW') a
  simpa only [guard, guarded, Multiset.map_add, Multiset.map_replicate] using hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
