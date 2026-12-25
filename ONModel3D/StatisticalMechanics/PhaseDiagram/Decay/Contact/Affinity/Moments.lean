module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Twin
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Comparison

/-! The moments of both copies in the field `s` along a common direction, and the reading of
one slot against this direction as a sum over the paths of distinct slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset Function FixedCenter.Large.Wick Stiffness.Predict


variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

/-- The means in the field `s` along `e`. -/
def field (β : τ → ℝ) (e : κ → ℝ) (s : ℝ) (a : τ) (k : κ) : ℝ := s * β a * e k

/-- The averaged squared norm on the slots of `T` in the field `s`. -/
def square (β : τ → ℝ) (e : κ → ℝ) (C : τ → τ → ℝ) (s : ℝ) (T : Finset τ) : ℝ :=
  moments univ (fun _ _ => 0) (field β e s) C (T.disjSum T)

variable {β : τ → ℝ} {e : κ → ℝ} {C : τ → τ → ℝ} {s : ℝ}

omit [Fintype τ] [DecidableEq κ] in
theorem pairing_swap [Fintype τ] (hC : ∀ a a', C a a' = C a' a) (b u : τ → κ → ℝ) (α : τ → κ → ℤˣ)
    (T T' : Finset τ) :
    pairing univ u b C α (T.disjSum T') = pairing univ u b C α (T'.disjSum T) := by
  have h1 : T.disjSum T' = (T'.disjSum T).map (Equiv.sumComm τ τ).toEmbedding := by
    ext x
    rcases x with x | x <;> simp
  rw [h1, pairing, double, matching_embed]
  · congr 1
    · funext x
      rcases x with x | x <;> rfl
    · funext x y
      rcases x with x | x <;> rcases y with y | y <;> rfl
  · intro x y
    simp only [hC (base x), mul_comm (reading univ u α (base x) _)]

omit [DecidableEq κ] in
theorem pairing_update {k : τ} {T T' : Finset τ} (h : k ∉ T) (h' : k ∉ T') (b u : τ → κ → ℝ)
    (α : τ → κ → ℤˣ) (x : κ → ℤˣ) :
    pairing univ u b C (update α k x) (T.disjSum T') = pairing univ u b C α (T.disjSum T') := by
  have hr : ∀ s ∈ T.disjSum T', reading univ u (update α k x) (base s) = reading univ u α (base s) := by
    intro s hs
    have hk : base s ≠ k := by
      rcases mem_disjSum.mp hs with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ne_of_mem_of_not_mem ha h
      · exact ne_of_mem_of_not_mem ha h'
    simp only [reading, mem_univ, ite_true, update_of_ne hk]
  refine matching_congr (fun s hs => ?_) fun s hs s' hs' _ => ?_
  · simp only [Stiffness.Predict.read, hr s hs]
  · simp only [hr s hs, hr s' hs']

/-- The component of a sign vector along `e` averages against another reading to the
component of that reading. -/
theorem avg_dot_dot (e x : κ → ℝ) :
    avg (fun s : κ → ℤˣ => dot e (sign s) * ∑ k, sign s k * x k) = dot e x := by
  have h (s : κ → ℤˣ) : dot e (sign s) * ∑ k, sign s k * x k =
      ∑ k, ∑ l, e k * x l * (sign s k * sign s l) := by
    rw [dot, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [h]
  simp only [avg_sum, avg_const_mul, avg_sign, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true, dot]

/-- The reading of the slot `k` along `e`, with the slots of `T` present in both copies. -/
def along (β : τ → ℝ) (e : κ → ℝ) (C : τ → τ → ℝ) (s : ℝ) (k : τ) (T : Finset τ) : ℝ :=
  avg fun α => dot e (sign (α k)) *
    pairing univ (fun _ _ => 0) (field β e s) C α ((insert k T).disjSum T)

theorem along_eq (hC : ∀ a a', C a a' = C a' a) (he : ∑ k, e k ^ 2 = 1) {k : τ} {T : Finset τ}
    (hk : k ∉ T) : along β e C s k T = s * (β k * square β e C s T) +
      ∑ j ∈ T, 2 * C k j * along β e C s j (T.erase j) := by
  let p (α : τ → κ → ℤˣ) (X : Finset (τ ⊕ τ)) := pairing univ (fun _ _ => 0) (field β e s) C α X
  have hins : (insert k T).disjSum T = insert (Sum.inl k) (T.disjSum T) := by
    ext x
    rcases x with x | x <;> simp
  have hkT : (Sum.inl k : τ ⊕ τ) ∉ T.disjSum T := by simp [hk]
  have hel (j : τ) : (T.disjSum T).erase (Sum.inl j) = (T.erase j).disjSum T := by
    ext x
    rcases x with x | x <;> simp
  have her (j : τ) : (T.disjSum T).erase (Sum.inr j) = T.disjSum (T.erase j) := by
    ext x
    rcases x with x | x <;> simp
  have hread (α : τ → κ → ℤˣ) (a : τ) : reading univ (fun _ _ => (0:ℝ)) α a = sign (α a) := by
    simp [reading]
  have h1 (α : τ → κ → ℤˣ) : p α ((insert k T).disjSum T) =
      s * β k * dot e (sign (α k)) * p α (T.disjSum T) +
        ∑ j ∈ T, 2 * C k j * ((∑ l, sign (α k) l * sign (α j) l) * p α (T.disjSum (T.erase j))) := by
    have hsym : ∀ x y : τ ⊕ τ, C (base x) (base y) * ∑ l, reading univ (fun _ _ => (0:ℝ)) α (base x) l *
        reading univ (fun _ _ => (0:ℝ)) α (base y) l = C (base y) (base x) *
          ∑ l, reading univ (fun _ _ => (0:ℝ)) α (base y) l * reading univ (fun _ _ => (0:ℝ)) α (base x) l :=
      fun x y => by simp only [hC (base x), mul_comm (reading univ _ α (base x) _)]
    have h2 := matching_insert (b := fun a : τ ⊕ τ =>
      Stiffness.Predict.read (reading univ (fun _ _ => (0:ℝ)) α) (field β e s) (base a)) hsym hkT
    rw [hins]
    refine h2.trans ?_
    rw [sum_disjSum]
    have h3 (j : τ) : matching (fun a : τ ⊕ τ =>
        Stiffness.Predict.read (reading univ (fun _ _ => (0:ℝ)) α) (field β e s) (base a))
        (fun x y => C (base x) (base y) * ∑ l, reading univ (fun _ _ => (0:ℝ)) α (base x) l *
          reading univ (fun _ _ => (0:ℝ)) α (base y) l) ((T.disjSum T).erase (Sum.inl j)) =
        p α (T.disjSum (T.erase j)) := by
      rw [hel]
      exact pairing_swap hC _ _ α _ _
    have h3' (j : τ) : matching (fun a : τ ⊕ τ =>
        Stiffness.Predict.read (reading univ (fun _ _ => (0:ℝ)) α) (field β e s) (base a))
        (fun x y => C (base x) (base y) * ∑ l, reading univ (fun _ _ => (0:ℝ)) α (base x) l *
          reading univ (fun _ _ => (0:ℝ)) α (base y) l) ((T.disjSum T).erase (Sum.inr j)) =
        p α (T.disjSum (T.erase j)) := by
      rw [her]
      rfl
    have hb : Stiffness.Predict.read (reading univ (fun _ _ => (0:ℝ)) α) (field β e s) k =
        s * β k * dot e (sign (α k)) := by
      simp only [Stiffness.Predict.read, hread, field, dot]
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have hq (j : τ) : C k j * ∑ l, reading univ (fun _ _ => (0:ℝ)) α k l *
        reading univ (fun _ _ => (0:ℝ)) α j l = C k j * ∑ l, sign (α k) l * sign (α j) l := by
      simp only [hread]
    rw [← sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg (· * p α (T.disjSum T)) hb) (sum_congr rfl fun j _ => ?_)
    refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) (hq j) (h3 j))
      (congrArg₂ (· * ·) (hq j) (h3' j))).trans ?_
    ring
  have hav (g : (κ → ℤˣ) → ℝ) (q : (τ → κ → ℤˣ) → ℝ) (hq : ∀ α x, q (update α k x) = q α) :
      avg (fun α : τ → κ → ℤˣ => g (α k) * q α) = avg g * avg q := by
    rw [← avg_update k]
    simp only [update_self, hq, avg_const_mul]
    rw [mul_comm, ← avg_const_mul]
    simp only [mul_comm]
  have hupT (α x) : p (update α k x) (T.disjSum T) = p α (T.disjSum T) :=
    pairing_update hk hk _ _ α x
  have hupE (j : τ) (α x) : p (update α k x) (T.disjSum (T.erase j)) = p α (T.disjSum (T.erase j)) :=
    pairing_update hk (fun h => hk (mem_of_mem_erase h)) _ _ α x
  have h4 : along β e C s k T = avg fun α => s * β k * (dot e (sign (α k)) ^ 2 * p α (T.disjSum T)) +
      ∑ j ∈ T, 2 * C k j * (dot e (sign (α k)) * (∑ l, sign (α k) l * sign (α j) l) *
        p α (T.disjSum (T.erase j))) := by
    refine congrArg avg (funext fun α => ?_)
    change _ * p α ((insert k T).disjSum T) = _
    rw [h1, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ => by ring
  rw [h4, avg_add, avg_const_mul, hav (fun x => dot e (sign x) ^ 2) _ hupT, avg_dot_sq, he, one_mul,
    avg_sum]
  congr 1
  · rw [mul_assoc]
    rfl
  refine sum_congr rfl fun j hj => ?_
  have hkj : j ≠ k := ne_of_mem_of_not_mem hj hk
  rw [avg_const_mul]
  congr 1
  have h5 : avg (fun x : κ → ℤˣ => avg fun α : τ → κ → ℤˣ => dot e (sign x) *
      (∑ l, sign x l * sign (α j) l) * p α (T.disjSum (T.erase j))) =
      avg fun α : τ → κ → ℤˣ => dot e (sign (α k)) * (∑ l, sign (α k) l * sign (α j) l) *
        p α (T.disjSum (T.erase j)) := by
    rw [← avg_update k fun α : τ → κ → ℤˣ => dot e (sign (α k)) * (∑ l, sign (α k) l * sign (α j) l) *
        p α (T.disjSum (T.erase j))]
    simp only [update_self, update_of_ne hkj, hupE]
  have h6 : avg (fun x : κ → ℤˣ => avg fun α : τ → κ → ℤˣ => dot e (sign x) *
      (∑ l, sign x l * sign (α j) l) * p α (T.disjSum (T.erase j))) =
      avg fun α : τ → κ → ℤˣ => dot e (sign (α j)) * p α (T.disjSum (T.erase j)) := by
    simp only [avg, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    have h7 := avg_dot_dot e (sign (α j))
    simp only [avg, sum_div] at h7
    rw [← h7, sum_mul, sum_div]
    exact sum_congr rfl fun x _ => by ring
  rw [← h5, h6, along, insert_erase hj]

theorem along_route (hC : ∀ a a', C a a' = C a' a) (he : ∑ k, e k ^ 2 = 1) : ∀ (n : ℕ) (T : Finset τ),
    T.card = n → ∀ k ∉ T, along β e C s k T =
      s * route (fun a a' => 2 * C a a') β (square β e C s) k T := by
  intro n
  induction n with
  | zero =>
    intro T hT k hk
    obtain rfl := card_eq_zero.mp hT
    rw [along_eq hC he hk, route_eq]
    simp
  | succ n ih =>
    intro T hT k hk
    rw [along_eq hC he hk, route_eq, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ih _ (by rw [card_erase_of_mem hj, hT, Nat.add_sub_cancel]) j (notMem_erase j T)]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
