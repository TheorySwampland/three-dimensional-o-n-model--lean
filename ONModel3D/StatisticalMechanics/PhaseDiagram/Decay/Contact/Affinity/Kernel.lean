module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Tensors on finitely many slots as functions of the colors, dimer-hit/color-wick.md (7).
Two copies are compared by exchanging their colors on a set of slots. The sizes are
normalized so that they multiply for tensors on disjoint sets of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity


variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The colors `β` on `W` and `α` elsewhere. -/
def mix (W : Finset ι) (α β : ι → κ) : ι → κ := fun k => if k ∈ W then β k else α k

omit [Fintype ι] [Fintype κ] in
theorem mix_mem {W : Finset ι} {k : ι} (h : k ∈ W) (α β : ι → κ) : mix W α β k = β k := ite_eq_left h

omit [Fintype ι] [Fintype κ] in
theorem mix_not {W : Finset ι} {k : ι} (h : k ∉ W) (α β : ι → κ) : mix W α β k = α k := ite_eq_right h

omit [Fintype ι] [Fintype κ] in
theorem mix_mix (W : Finset ι) (α β : ι → κ) : mix W (mix W α β) (mix W β α) = α := by
  funext k
  by_cases h : k ∈ W <;> simp [mix, h]

/-- The exchange of the two copies on `W`. -/
def exchange (W : Finset ι) : ((ι → κ) × (ι → κ)) ≃ ((ι → κ) × (ι → κ)) where
  toFun p := (mix W p.1 p.2, mix W p.2 p.1)
  invFun p := (mix W p.1 p.2, mix W p.2 p.1)
  left_inv p := by simp only [mix_mix, Prod.mk.eta]
  right_inv p := by simp only [mix_mix, Prod.mk.eta]

/-- The function depends only on the colors of `S`. -/
def Reads (S : Finset ι) (f : (ι → κ) → ℂ) : Prop :=
  ∀ α β : ι → κ, (∀ k ∈ S, α k = β k) → f α = f β

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem Reads.mono {S T : Finset ι} {f : (ι → κ) → ℂ} (h : Reads S f) (hs : S ⊆ T) : Reads T f :=
  fun α β hh => h α β fun k hk => hh k (hs hk)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem Reads.mul {S : Finset ι} {f g : (ι → κ) → ℂ} (h : Reads S f) (h' : Reads S g) :
    Reads S fun α => f α * g α := fun α β hh => by
  simp only [h α β hh, h' α β hh]

/-- The squared norm of a tensor on the slots of `S`. -/
def size (S : Finset ι) (f : (ι → κ) → ℂ) : ℝ :=
  (∑ α, ‖f α‖ ^ 2) * (Fintype.card κ : ℝ) ^ S.card / (Fintype.card κ : ℝ) ^ Fintype.card ι

theorem size_nonneg (S : Finset ι) (f : (ι → κ) → ℂ) : 0 ≤ size S f := by
  unfold size
  positivity

theorem size_univ [Nonempty κ] (f : (ι → κ) → ℂ) : size Finset.univ f = ∑ α, ‖f α‖ ^ 2 := by
  have h : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [size, Finset.card_univ, mul_div_assoc, div_self h, mul_one]

/-- Independence of tensors on disjoint sets of slots. -/
theorem sum_product {S T : Finset ι} (h : Disjoint S T) {f g : (ι → κ) → ℂ}
    (hf : Reads S f) (hg : Reads T g) :
    (∑ α, ‖f α * g α‖ ^ 2) * (Fintype.card κ : ℝ) ^ Fintype.card ι =
      (∑ α, ‖f α‖ ^ 2) * ∑ α, ‖g α‖ ^ 2 := by
  have h1 : (∑ p : (ι → κ) × (ι → κ), ‖f p.1 * g p.1‖ ^ 2) =
      (∑ α, ‖f α * g α‖ ^ 2) * (Fintype.card κ : ℝ) ^ Fintype.card ι := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow,
      ← Finset.mul_sum]
    ring
  rw [← h1, ← (exchange T).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have e1 : f (mix T α β) = f α := hf _ _ fun k hk =>
    mix_not (Finset.disjoint_left.mp h hk) _ _
  have e2 : g (mix T α β) = g β := hg _ _ fun k hk => mix_mem hk _ _
  simp only [exchange, Equiv.coe_fn_mk, e1, e2, norm_mul, mul_pow]

theorem size_mul [Nonempty κ] {S T : Finset ι} (h : Disjoint S T) {f g : (ι → κ) → ℂ}
    (hf : Reads S f) (hg : Reads T g) :
    size (S ∪ T) (fun α => f α * g α) = size S f * size T g := by
  have hc : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hp := sum_product h hf hg
  unfold size
  rw [Finset.card_union_of_disjoint h, pow_add]
  field_simp
  linear_combination hp

/-- The number of colorings with one prescribed color. -/
theorem sum_slot [DecidableEq κ] (k : ι) (h : κ → ℝ) :
    (∑ α : ι → κ, h (α k)) * (Fintype.card κ : ℝ) = (∑ c, h c) * (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  have h1 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ))
    fun i c => if i = k then h c else (1 : ℝ)
  simp only [Fintype.piFinset_univ, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [← h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    show (∑ j, if k = k then h j else (1 : ℝ)) = ∑ j, h j by simp only [ite_true]]
  have h2 : ∀ i ∈ Finset.univ.erase k, (∑ c, if i = k then h c else (1 : ℝ)) = Fintype.card κ :=
    fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)]

/-- A tensor on one slot. -/
theorem size_single [Nonempty κ] [DecidableEq κ] (k : ι) (e : κ → ℂ) :
    size {k} (fun α : ι → κ => e (α k)) = ∑ c, ‖e c‖ ^ 2 := by
  have hc : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [size, Finset.card_singleton, pow_one, sum_slot k fun c => ‖e c‖ ^ 2, mul_div_assoc,
    div_self hc, mul_one]

/-- A tensor on two slots. -/
theorem size_double [Nonempty κ] [DecidableEq κ] {j k : ι} (h : j ≠ k) (Q : κ → κ → ℂ) :
    size {j, k} (fun α : ι → κ => Q (α j) (α k)) = ∑ c, ∑ d, ‖Q c d‖ ^ 2 := by
  have hc : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h1 : (∑ α : ι → κ, ‖Q (α j) (α k)‖ ^ 2) * (Fintype.card κ : ℝ) ^ Fintype.card ι =
      ∑ c, (∑ α : ι → κ, if α j = c then (1 : ℝ) else 0) * ∑ α : ι → κ, ‖Q c (α k)‖ ^ 2 := by
    have h2 (c : κ) := sum_product (κ := κ) (Finset.disjoint_singleton.mpr h)
      (f := fun α => if α j = c then (1 : ℂ) else 0) (g := fun α => Q c (α k))
      (fun α β hh => by simp only [hh j (Finset.mem_singleton_self j)])
      (fun α β hh => by simp only [hh k (Finset.mem_singleton_self k)])
    have h3 (c : κ) (α : ι → κ) : ‖(if α j = c then (1 : ℂ) else 0)‖ ^ 2 =
        if α j = c then (1 : ℝ) else 0 := by split_ifs <;> simp
    simp only [h3] at h2
    rw [← Finset.sum_congr rfl fun c _ => h2 c, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single (α j) (fun c _ hh => by rw [ite_eq_right (Ne.symm hh)]; simp)
      (fun hh => absurd (Finset.mem_univ _) hh)]
    simp
  have h4 (c : κ) := sum_slot (κ := κ) j fun d => if d = c then (1 : ℝ) else 0
  have h5 (c : κ) := sum_slot (κ := κ) k fun d => ‖Q c d‖ ^ 2
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul] at h4
  rw [size, Finset.card_pair h, div_eq_iff hc]
  apply mul_right_cancel₀ hc
  calc _ = ∑ c, ((∑ α : ι → κ, if α j = c then (1 : ℝ) else 0) * Fintype.card κ) *
        ((∑ α : ι → κ, ‖Q c (α k)‖ ^ 2) * Fintype.card κ) := by
        rw [mul_right_comm, h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        simp only [h4, h5]
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
