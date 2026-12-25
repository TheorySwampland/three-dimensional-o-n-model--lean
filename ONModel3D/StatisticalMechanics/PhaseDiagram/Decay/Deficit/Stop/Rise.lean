module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Endpoint

/-! The rows which go on to the next order, positive/controller.md (8). If the observed face is
close to the last slot of a table, then the shape weights of the table with and without the
observed site are comparable, and the square sum over the observed site is paid by the square
of the radius times the square sum of the next order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

namespace Shape

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : ℝ} {L T : ℕ}

theorem weight_equiv (φ : κ ≃ ι) (h : ι → ℕ) : weight A L T (h ∘ φ) = weight A L T h := by
  refine le_antisymm ?_ (weight_comp φ.toEmbedding)
  have := weight_comp (A := A) (L := L) (T := T) (h := h ∘ φ) φ.symm.toEmbedding
  refine this.trans (le_of_eq (congrArg (weight A L T) (funext fun a => ?_)))
  simp

/-- The ratio of the weights when a last label is added at a small distance. -/
theorem weight_rise (hL : 1 ≤ L) {r : ℕ} {h : Fin r → ℕ} {i : ℕ} (hi : ∀ a, i ≤ h a)
    (hg : r = 0 ∨ ∃ a, ((h a - i : ℕ) : ℝ) * load A L r ≤ T) :
    weight A L T h ≤ Real.exp 1 * weight A L T (Fin.cons i h : Fin (r+1) → ℕ) := by
  have he : (Fin.cons i h : Fin (r+1) → ℕ) = (fun o : Option (Fin r) => o.elim i h) ∘
      finSuccEquiv r := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a <;> simp
  rw [he,weight_equiv,weight,weight,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  suffices cost A L T (fun o : Option (Fin r) => o.elim i h) / T ≤ cost A L T h / T + 1 by linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : cost A L T (fun o : Option (Fin 0) => o.elim i h) = 0 := by
      refine sum_eq_zero fun t _ => ?_
      split_ifs with ht
      · obtain ⟨o,ho⟩ := ht
        have h1 : above (fun o : Option (Fin 0) => o.elim i h) t = 0 := by
          rw [above,card_eq_zero,filter_eq_empty_iff]
          rintro (_ | a) _
          · cases o with
            | none => exact not_lt.mpr ho
            | some a => exact a.elim0
          · exact a.elim0
        rw [h1,load]
        rw [Icc_eq_empty (by omega),sum_empty]
      · rfl
    rw [h0,zero_div]
    exact add_nonneg (div_nonneg cost_nonneg T.cast_nonneg) zero_le_one
  · obtain ⟨a,ha⟩ := hg.resolve_left hr.ne'
    obtain ⟨z,-,hz⟩ := exists_min_image univ h ⟨a,mem_univ a⟩
    have h1 := cost_option (A := A) (L := L) (T := T) (fun b => hz b (mem_univ b)) (hi z)
    rw [Fintype.card_fin] at h1
    have h2 : ((h z - i : ℕ) : ℝ) * load A L r ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (hz a (mem_univ a)) i))
        (load_nonneg A L r)).trans ha
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hT' : (0:ℝ) < T := Nat.cast_pos.mpr hT
      rw [div_add_one hT'.ne']
      exact div_le_div_of_nonneg_right (h1.trans (by linarith)) hT'.le

end Shape

namespace Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m r : ℕ} {site : Fin K → V}

/-- A table at a step whose last slot is close to the observed site. -/
def Rising (A : ℝ) (L T : ℕ) (site : Fin K → V) (H : V → ℕ) (k : Fin K) (x : Fin r → V) : Prop :=
  (∀ a, H (site k) ≤ H (x a)) ∧
    (r = 0 ∨ ∃ a, ((H (x a) - H (site k) : ℕ) : ℝ) * Shape.load A L r ≤ T)

/-- The square weight of a table of the order `r`. -/
def square (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) (x : Fin r → V) : ℝ :=
  Shape.weight A L T (H ∘ x) / (r.factorial * v ^ (2*r))

open scoped Classical in
/-- The square sum over the observed site on the rising rows is at most `v ^ 2` times the square
sum of the next order. The labels `l`, `l'` may restrict a slot outside `S`. -/
theorem rise_le {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hr : r+1 ≤ 2*m) {τ : ℝ}
    {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ τ/m) (S : Finset (Fin (r+1))) (hS : r+1 ≤ 2 * #S)
    {φ : Fin K → (Fin (r+1) → V) → ℝ}
    (hφ : ∀ k (π : Equiv.Perm (Fin (r+1))) y, φ k (y ∘ π) = φ k y) {l : (Fin r → V) → ℝ}
    {l' : (Fin (r+1) → V) → ℝ} (hl0 : ∀ x, 0 ≤ l x) (hl0' : ∀ y, 0 ≤ l' y)
    (hl : ∀ a ∈ S, ∀ i, ∀ x : Fin r → V, l' (a.insertNth i x) = l x) :
    ∑ k, s k * ∑ x : Fin r → V, l x * (alive site m x k * (if Rising A L T site H k x then
      square A L T H v x * φ k (Fin.cons (site k) x) ^ 2 else 0)) ≤
      16 * Real.exp 1 * τ * v^2 * ∑ y, ∑ k : Fin K, l' y * (mass site m y k *
        (square A L T H v y * φ k y ^ 2)) := by
  let f : Fin K → (Fin (r+1) → V) → ℝ := fun k y => Shape.weight A L T (H ∘ y) * φ k y ^ 2
  have hf0 (k y) : 0 ≤ f k y := mul_nonneg Shape.weight_pos.le (sq_nonneg _)
  have hf (k) (π : Equiv.Perm (Fin (r+1))) (y) : f k (y ∘ π) = f k y := by
    simp only [f,hφ]
    rw [← Function.comp_assoc,Shape.weight_equiv π (H ∘ y)]
  have h1 := share_le hm hr hs S hf0 hf hl0 hl0' hl
  let c : ℝ := Real.exp 1 / (r.factorial * v^(2*r))
  have hc : 0 ≤ c := by positivity
  have h2 (k : Fin K) (x : Fin r → V) : (if Rising A L T site H k x then
      square A L T H v x * φ k (Fin.cons (site k) x) ^ 2 else 0) ≤ c * f k (Fin.cons (site k) x) := by
    split_ifs with h
    · have h3 := Shape.weight_rise (A := A) hL (h := H ∘ x) h.1 h.2
      have h4 : (Fin.cons (H (site k)) (H ∘ x) : Fin (r+1) → ℕ) = H ∘ Fin.cons (site k) x := by
        funext a
        refine Fin.cases ?_ (fun b => ?_) a <;> simp
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (φ k (Fin.cons (site k) x)))
      have h6 : 0 < (r.factorial : ℝ) * v^(2*r) := by positivity
      rw [square,div_mul_eq_mul_div,div_le_iff₀ h6]
      refine h5.trans (le_of_eq ?_)
      simp only [c,f]
      field_simp
    · exact mul_nonneg hc (hf0 _ _)
  have h3 : ∑ k, s k * ∑ x : Fin r → V, l x * (alive site m x k * (if Rising A L T site H k x then
      square A L T H v x * φ k (Fin.cons (site k) x) ^ 2 else 0)) ≤
        c * ∑ k, s k * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x)) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_left_comm,mul_sum (a := c)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hs k).1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 k x)
      (alive_nonneg (site := site) (m := m) x k)) (hl0 x)
    refine this.trans (le_of_eq ?_)
    ring
  refine h3.trans ?_
  have hS0 : (0:ℝ) < #S := Nat.cast_pos.mpr (by omega)
  have hS' : ((r+1 : ℕ) : ℝ) ≤ 2 * #S := by exact_mod_cast hS
  have h4 : ∑ y, ∑ k : Fin K, l' y * (mass site m y k * (square A L T H v y * φ k y ^ 2)) =
      (((r+1).factorial : ℝ) * v^(2*(r+1)))⁻¹ *
        ∑ y, ∑ k : Fin K, l' y * (mass site m y k * f k y) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [square,f]
    ring
  rw [h4]
  set Z := ∑ y, ∑ k : Fin K, l' y * (mass site m y k * f k y)
  set X := ∑ k, s k * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x))
  have h0 : 0 ≤ X := sum_nonneg fun k _ => mul_nonneg (hs k).1 (sum_nonneg fun x _ =>
    mul_nonneg (hl0 x) (mul_nonneg (alive_nonneg x k) (hf0 _ _)))
  have h5 : ((r+1 : ℕ) : ℝ) * X ≤ 16 * τ * Z := by
    have := mul_le_mul_of_nonneg_right hS' h0
    linarith
  have h6 : c * X = Real.exp 1 * v^2 * (((r+1).factorial : ℝ) * v^(2*(r+1)))⁻¹ *
      (((r+1 : ℕ) : ℝ) * X) := by
    simp only [c]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  ring

end Endpoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
