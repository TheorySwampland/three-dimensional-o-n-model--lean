module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Square
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Result

/-! The matrix bound for the unit spins at given lengths, applied to the drift
of a vector field in the lengths, uniform-phase-diagram/arm/radial.md, lines
60–80. The new sites whose length is of order one form an independent set
with bounded couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open Lift (Local Near star mem_star)

variable {I E P : Type} {N : ℕ+} {a b : Fin N} {R : ℝ} {d : ℕ} {k K : ℝ}

namespace Frame

end Frame

/-- The matrix bound of `Lift.SpinBound` with a fixed constant. -/
def SpinAt (N : ℕ+) (d : ℕ) (k K c : ℝ) : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ) (h : I → ℝ) (S : Finset I),
    Local u v J h S d k K → ∀ (a b : Fin N), a ≠ b → ∀ x : I → ℝ,
      c * ∑ i ∈ S, mean (Plane.energy a u v J h 0)
          (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2 ≤
        ∑ i, ∑ j, x i * x j *
          (mean (Plane.energy a u v J h 0) (fun σ => (σ i).val b * (σ j).val b) -
            (mean (Plane.energy a u v J h 0) (fun σ => (σ i).val a * (σ j).val a) -
              mean (Plane.energy a u v J h 0) (fun σ => (σ i).val a) *
                mean (Plane.energy a u v J h 0) fun σ => (σ j).val a))

namespace Frame

/-- Bounds on the graph and its parameters. The new sites replace a matching. -/
structure Admissible (M : Frame I E P) (d : ℕ) (k K : ℝ) : Prop extends M.Ferromagnetic where
  loopless : ∀ p, M.left p ≠ M.right p
  left_left : ∀ p q, M.left p = M.left q → p = q
  left_right : ∀ p q, M.left p = M.right q → p = q
  right_right : ∀ p q, M.right p = M.right q → p = q
  lower : ∀ p, k ≤ M.strength p
  upper : ∀ p, M.strength p ≤ K
  degree : ∀ i, ∀ s : Finset E, (∀ e ∈ s, M.source e = i ∨ M.target e = i) → s.card ≤ d
  coupling_le : ∀ e, M.coupling e ≤ K
  field_le : ∀ i, M.field i ≤ 1
  pull_le : M.pull ≤ 1
  one_le : 1 ≤ K

variable {M : Frame I E P} [Fintype P]

/-- The new sites whose length is of order one. -/
def shell (t : P → ℝ) : Finset (I ⊕ P) := by
  classical
  exact Finset.map ⟨Sum.inr, Sum.inr_injective⟩
    (Finset.univ.filter fun p => 1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2)

omit [Fintype P] in
theorem shell_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : 1 ≤ x ^ 2 / 2) (h2 : x ^ 2 / 2 ≤ 2) :
    1 ≤ x ∧ x ≤ 2 := ⟨by nlinarith only [h0, h1], by nlinarith only [h0, h2]⟩

theorem mem_shell {t : P → ℝ} {j : I ⊕ P} : j ∈ shell t ↔
    ∃ p, (1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2) ∧ Sum.inr p = j := by
  simp [shell]

variable [Fintype E]

omit [Fintype P] [Fintype E] in
theorem near_new {t : P → ℝ} {p : P} {j : I ⊕ P}
    (h : Near M.tail M.head (M.bond t) (Sum.inr p) j) :
    j = Sum.inr p ∨ j = Sum.inl (M.left p) ∨ j = Sum.inl (M.right p) := by
  rcases h with h | ⟨e, -, h⟩
  · exact Or.inl h
  · rcases e with e | q | q <;> rcases h with h | h <;>
      simp only [tail, head, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, reduceCtorEq,
        and_false, false_and, Sum.inr.injEq] at h
    · obtain ⟨rfl, h⟩ := h
      exact Or.inr (Or.inl h.symm)
    · obtain ⟨rfl, h⟩ := h
      exact Or.inr (Or.inr h.symm)

/-- The edges near a new site are old edges or its own edges. -/
theorem star_new (hM : M.Admissible d k K) {t : P → ℝ} {p : P} {j : I ⊕ P}
    (h : Near M.tail M.head (M.bond t) (Sum.inr p) j) {e : P ⊕ P}
    (he : Sum.inr e ∈ star M.tail M.head (M.bond t) j) : e = Sum.inl p ∨ e = Sum.inr p := by
  have h1 := (mem_star.mp he).2
  rcases near_new h with rfl | rfl | rfl <;> rcases e with q | q <;>
    simp only [tail, head, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, reduceCtorEq,
      or_false, false_or, Sum.inr.injEq, Sum.inl.injEq] at h1
  · exact Or.inl (congrArg _ h1)
  · exact Or.inr (congrArg _ h1)
  · exact Or.inl (congrArg _ (hM.left_left _ _ h1))
  · exact Or.inr (congrArg _ (hM.left_right _ _ h1.symm).symm)
  · exact Or.inl (congrArg _ (hM.left_right _ _ h1))
  · exact Or.inr (congrArg _ (hM.right_right _ _ h1))

theorem local_bounds (hM : M.Admissible d k K) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (hk : 0 ≤ k) :
    Local M.tail M.head (M.bond t) (M.tilt t) (shell t) (d + 2) k (2 * K) where
  coupling_nonneg := hM.toFerromagnetic.bond ht
  field_nonneg := hM.toFerromagnetic.tilt ht
  independent e _ h := by
    obtain ⟨p, -, h⟩ := mem_shell.mp h.2
    rcases e with e | q | q <;> simp [head] at h
  lower e _ h := by
    have hb (p : P) (h : (Sum.inr p : I ⊕ P) ∈ shell t) : k ≤ t p * M.strength p := by
      obtain ⟨q, hq, h⟩ := mem_shell.mp h
      obtain rfl := Sum.inr_injective h
      have h1 := (shell_bounds (ht q) hq.1 hq.2).1
      have h2 := hM.lower q
      nlinarith only [h1, h2, hk]
    rcases h with h | h
    · rcases e with e | q | q
      · obtain ⟨p, -, h⟩ := mem_shell.mp h
        simp [tail] at h
      · exact hb q h
      · exact hb q h
    · obtain ⟨p, -, h⟩ := mem_shell.mp h
      rcases e with e | q | q <;> simp [head] at h
  degree i hi j hj := by
    classical
    obtain ⟨p, -, rfl⟩ := mem_shell.mp hi
    let s : Finset E := Finset.univ.filter fun e => Sum.inl e ∈ star M.tail M.head (M.bond t) j
    have hs : s.card ≤ d := by
      rcases near_new hj with rfl | rfl | rfl
      · have h0 : s = ∅ := Finset.filter_eq_empty_iff.mpr fun e _ h => by
          have := (mem_star.mp h).2
          simp [tail, head] at this
        rw [h0, Finset.card_empty]
        exact Nat.zero_le d
      · refine hM.degree (M.left p) s fun e he => ?_
        have := (mem_star.mp (Finset.mem_filter.mp he).2).2
        simpa [tail, head] using this
      · refine hM.degree (M.right p) s fun e he => ?_
        have := (mem_star.mp (Finset.mem_filter.mp he).2).2
        simpa [tail, head] using this
    have hc : star M.tail M.head (M.bond t) j ⊆ s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        {Sum.inr (Sum.inl p), Sum.inr (Sum.inr p)} := by
      intro e he
      rcases e with e | e
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
      · refine Finset.mem_union_right _ ?_
        rcases star_new hM hj he with rfl | rfl <;> simp
    refine (Finset.card_le_card hc).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map]
    exact add_le_add hs Finset.card_le_two
  upper i hi j hj e he := by
    obtain ⟨p, hp, rfl⟩ := mem_shell.mp hi
    have h2 := (shell_bounds (ht p) hp.1 hp.2).2
    have hK := hM.one_le
    have hb : t p * M.strength p ≤ 2 * K :=
      mul_le_mul h2 (hM.upper p) (hM.strength p) zero_le_two
    rcases e with e | e
    · refine (hM.coupling_le e).trans ?_
      linarith only [hK]
    · rcases star_new hM hj he with rfl | rfl <;> exact hb
  field i hi j hj := by
    obtain ⟨p, hp, rfl⟩ := mem_shell.mp hi
    have h2 := (shell_bounds (ht p) hp.1 hp.2).2
    have hK := hM.one_le
    rcases j with i | q
    · refine (hM.field_le i).trans ?_
      linarith only [hK]
    · rcases near_new hj with h | h | h <;> simp only [reduceCtorEq, Sum.inr.injEq] at h
      subst h
      calc t q * M.pull ≤ 2 * 1 := mul_le_mul h2 hM.pull_le hM.pull zero_le_two
        _ ≤ 2 * K := by linarith only [hK]

variable [Fintype I]

theorem moment_pos (M : Frame I E P) (a : Fin N) (t : P → ℝ) : 0 < M.moment a 1 t := by
  have h := LeeYang.partition_pos (continuous_ev (M.action a t))
  rw [moment_apply]
  simp only [total, ev_one, one_mul]
  exact h

theorem moment_eq (M : Frame I E P) (a : Fin N) (t : P → ℝ) (q : Poly (I ⊕ P) N)
    {F : (I ⊕ P → Spin N) → ℝ} (hF : ∀ σ, ev q σ = F σ) : M.moment a q t = M.moment a 1 t *
      mean (Plane.energy a M.tail M.head (M.bond t) (M.tilt t) 0) F := by
  have hz := (M.moment_pos a t).ne'
  rw [← Lift.energy_eq]
  have h : partition (ev (M.action a t)) = M.moment a 1 t := by
    simp only [moment_apply, total, ev_one, one_mul]
    rfl
  change _ = _ * mean (ev (M.action a t)) F
  rw [mean, h, mul_div_cancel₀ _ hz, moment_apply, total]
  simp only [hF]

variable [DecidableEq I] [DecidableEq P]

/-- The coefficients of the divergence at all sites. -/
def load (M : Frame I E P) (W : P → MvPolynomial P ℝ) (t : P → ℝ) : I ⊕ P → ℝ :=
  Sum.elim (fun i => ∑ p, M.strength p * val (W p) t *
    ((if M.left p = i then 1 else 0) + if M.right p = i then 1 else 0)) fun p => val (gap W p) t

omit [Fintype E] [DecidableEq P] in
theorem collect_apply (M : Frame I E P) (W : P → MvPolynomial P ℝ)
    (F : I ⊕ P → C(P → ℝ, ℝ)) (t : P → ℝ) :
    M.collect W F t = ∑ j, M.load W t j * F j t := by
  have h : ∑ i, M.load W t (Sum.inl i) * F (Sum.inl i) t = ∑ p, M.strength p * (val (W p) t *
      (F (Sum.inl (M.left p)) t + F (Sum.inl (M.right p)) t)) := by
    simp only [load, Sum.elim_inl, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_sum_type, h, collect, ContinuousMap.sum_apply, add_comm,
    ← Finset.sum_add_distrib]
  rfl

omit [DecidableEq P] in
/-- The square of the drift dominates the averaged square and a diagonal term. -/
theorem square_add_le {c : ℝ} (hc : SpinAt N (d + 2) k (2 * K) c)
    (hM : M.Admissible d k K) (hk : 0 ≤ k) (hab : a ≠ b) (W : P → MvPolynomial P ℝ)
    {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) :
    M.moment a 1 t * (M.square W a b t + c * ∑ p, (if 1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2 then
        val (gap W p) t ^ 2 * M.dif a b (Sum.inr p) (Sum.inr p) t else 0)) ≤
      (val (M.supply W) t * M.moment a 1 t + M.collect W (M.mag a) t) ^ 2 := by
  let z := M.moment a 1 t
  let H := Plane.energy a M.tail M.head (M.bond t) (M.tilt t) (0 : (I ⊕ P → Spin N) → ℝ)
  let x (j : I ⊕ P) : ℝ := M.load W t j * arm j t
  let m (j : I ⊕ P) : ℝ := mean H fun σ => (σ j).val a
  let A (i j : I ⊕ P) : ℝ := mean H fun σ => (σ i).val a * (σ j).val a
  let B (i j : I ⊕ P) : ℝ := mean H fun σ => (σ i).val b * (σ j).val b
  have hz : 0 < z := M.moment_pos a t
  have hH : Continuous H := Plane.continuous_energy continuous_const
  have hv (j : I ⊕ P) (l : Fin N) : Continuous fun σ : I ⊕ P → Spin N => (σ j).val l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply j))
  have hs := hc (I ⊕ P) (E ⊕ (P ⊕ P)) M.tail M.head (M.bond t) (M.tilt t) (shell t)
    (local_bounds hM ht hk) a b hab x
  change _ ≤ ∑ i, ∑ j, x i * x j * (B i j - (A i j - m i * m j)) at hs
  have h1 (j : I ⊕ P) : M.mag a j t = arm j t * (z * m j) := by
    rw [mag, ContinuousMap.mul_apply, M.moment_eq a t (X (j, a)) fun σ => ev_X _ _]
  have h2 (i j : I ⊕ P) : M.dif a b i j t = arm i t * arm j t * (z * (A i j - B i j)) := by
    have h := LayerBridge.Capacity.mean_sub H (F := fun σ => (σ i).val a * (σ j).val a)
      (G := fun σ => (σ i).val b * (σ j).val b) ((hv i a).mul (hv j a)) ((hv i b).mul (hv j b)) hH
    rw [dif, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      M.moment_eq a t (F := fun σ => (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b) _
        fun σ => by rw [pairing, ev_sub, ev_mul, ev_mul, ev_X, ev_X, ev_X, ev_X]]
    exact congrArg (fun x => arm i t * arm j t * (z * x)) h
  have e1 : M.collect W (M.mag a) t = z * ∑ j, x j * m j := by
    rw [collect_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h1]; dsimp only [x]; ring
  have e2 : (M.collect W fun j => M.collect W fun i => M.dif a b i j) t =
      z * ∑ i, ∑ j, x i * x j * (A i j - B i j) := by
    rw [collect_apply, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [collect_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h2]; dsimp only [x]; ring
  have e3 : ∑ p, (if 1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2 then
      val (gap W p) t ^ 2 * M.dif a b (Sum.inr p) (Sum.inr p) t else 0) =
      z * ∑ i ∈ shell t, mean H (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2 := by
    classical
    rw [shell, Finset.sum_map, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by congr) fun p _ => ?_
    split_ifs
    · have h := LayerBridge.Capacity.mean_sub H (F := fun σ => (σ (Sum.inr p)).val a ^ 2)
        (G := fun σ => (σ (Sum.inr p)).val b ^ 2) ((hv _ a).pow 2) ((hv _ b).pow 2) hH
      dsimp only [Function.Embedding.coeFn_mk]
      rw [h2, h]
      simp only [A, B, x, load, Sum.elim_inr, arm_new, sq]
      ring
    · rw [mul_zero]
  have e4 : ∑ i, ∑ j, x i * x j * (B i j - (A i j - m i * m j)) =
      (∑ j, x j * m j) ^ 2 - ∑ i, ∑ j, x i * x j * (A i j - B i j) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e4] at hs
  have e5 : M.square W a b t = val (M.supply W) t ^ 2 * z +
      2 * val (M.supply W) t * (z * ∑ j, x j * m j) +
        z * ∑ i, ∑ j, x i * x j * (A i j - B i j) := by
    rw [← e1, ← e2]
    rfl
  rw [e5, e3, e1]
  have := mul_le_mul_of_nonneg_left hs (sq_nonneg z)
  change z * _ ≤ (_ * z + _) ^ 2
  nlinarith only [this]


end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
