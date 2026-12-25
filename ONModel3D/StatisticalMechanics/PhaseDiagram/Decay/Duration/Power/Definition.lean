module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! The exchange of reconnect/power.md in abstract form. Every long centre `c` has
one positive and one negative site, its fixed site is the positive one if `s c` holds
and the negative one otherwise, and the other site is the auxiliary one. All
other labels are ordinary and have weight one. The cost of every step is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]

/-- The weight of a single label. -/
def weight (a : C → ℝ) : C ⊕ O → ℝ
  | .inl c => a c
  | .inr _ => 1

/-- The bound of a pairing divided by the two weights. -/
def link (η : ℝ) : C ⊕ O → C ⊕ O → ℝ
  | .inl c, .inl d => if c = d then 1 else η
  | .inr _, .inr _ => 1
  | _, _ => η

/-- The input of the recursion for tables `F P M` with at most `m` labels of each sign. -/
structure Dipolar (F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ) (s : C → Bool)
    (a B : C → ℝ) (K η : ℝ) (m : ℕ) : Prop where
  pos : ∀ c, 0 < a c
  double_nonneg : ∀ c, 0 ≤ B c
  one_le : 1 ≤ K
  link_nonneg : 0 ≤ η
  small : 64 * (m : ℝ) ^ 3 * η ≤ 1
  nonneg : ∀ P M, 0 ≤ F P M
  empty : F 0 0 = 1
  exchange : ∀ (G E P M P' M' : Multiset (C ⊕ O)) (x : C ⊕ O),
    √(F (G + x ::ₘ P) (E + M) * F (G + P') (E + M')) ≤
      (M.map fun y => √(F (G + P) (E + M.erase y) * F (G + x ::ₘ P') (E + y ::ₘ M'))).sum +
      (P'.map fun y => √(F (G + y ::ₘ P) (E + M) * F (G + x ::ₘ P'.erase y) (E + M'))).sum
  exchange_neg : ∀ (G E P M P' M' : Multiset (C ⊕ O)) (x : C ⊕ O),
    √(F (E + M) (G + x ::ₘ P) * F (E + M') (G + P')) ≤
      (M.map fun y => √(F (E + M.erase y) (G + P) * F (E + y ::ₘ M') (G + x ::ₘ P'))).sum +
      (P'.map fun y => √(F (E + M) (G + y ::ₘ P) * F (E + M') (G + x ::ₘ P'.erase y))).sum
  row : ∀ P M, F P M ≤ (P.map (weight a)).prod * (M.map (weight a)).prod *
    (M.map fun y => (P.map fun x => link η x y).sum).prod
  row_neg : ∀ P M, F M P ≤ (P.map (weight a)).prod * (M.map (weight a)).prod *
    (M.map fun y => (P.map fun x => link η x y).sum).prod
  dipole : ∀ c, F {.inl c} {.inl c} = a c ^ 2
  triple : ∀ c x y, s c = true →
    F {.inl c, .inl c} {x, y} ≤ K * B c * (weight a x * weight a y)
  triple_neg : ∀ c x y, s c = false →
    F {x, y} {.inl c, .inl c} ≤ K * B c * (weight a x * weight a y)
  mirror : ∀ c d, s c = true → s d = false →
    F {.inl c, .inl c, .inl d} {.inl c, .inl d, .inl d} ≤ K * (B c * B d * (a c * a d))

variable {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η : ℝ} {m : ℕ}

/-- Exchange the two signs. -/
theorem Dipolar.flip (h : Dipolar F s a B K η m) :
    Dipolar (fun P M => F M P) (fun c => !s c) a B K η m where
  pos := h.pos
  double_nonneg := h.double_nonneg
  one_le := h.one_le
  link_nonneg := h.link_nonneg
  small := h.small
  nonneg P M := h.nonneg M P
  empty := h.empty
  exchange := h.exchange_neg
  exchange_neg := h.exchange
  row := h.row_neg
  row_neg := h.row
  dipole := h.dipole
  triple c x y hc := h.triple_neg c x y (by simpa using hc)
  triple_neg c x y hc := h.triple c x y (by simpa using hc)
  mirror c d hc hd := by
    have hm := h.mirror d c (by simpa using hd) (by simpa using hc)
    have hl : ({.inl c, .inl d, .inl d} : Multiset (C ⊕ O)) = {.inl d, .inl d, .inl c} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    have hr : ({.inl c, .inl c, .inl d} : Multiset (C ⊕ O)) = {.inl d, .inl c, .inl c} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    rw [hl, hr]
    exact hm.trans_eq (by ring)

theorem Dipolar.weight_pos (h : Dipolar F s a B K η m) (x : C ⊕ O) : 0 < weight a x := by
  cases x with
  | inl c => exact h.pos c
  | inr o => exact one_pos

theorem Dipolar.prod_pos (h : Dipolar F s a B K η m) (P : Multiset (C ⊕ O)) :
    0 < (P.map (weight a)).prod := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons x P ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (h.weight_pos x) ih

omit [DecidableEq O] in
theorem link_comm (η : ℝ) (x y : C ⊕ O) : link η x y = link η y x := by
  rcases x with c | o <;> rcases y with d | p <;> simp [link, eq_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
