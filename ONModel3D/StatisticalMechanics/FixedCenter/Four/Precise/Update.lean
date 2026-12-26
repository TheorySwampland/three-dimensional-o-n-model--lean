module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Increment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.High

/-! When an unread pendant is observed, the new lattice posterior is the old one
tilted by its conditional density. This avoids a small-ball approximation to the
exact outer-coordinate record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Information PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T]
  (hab : a ≠ b) {s h β : ℝ}

def mask (S : Finset (Vertex T)) (x : T) : Bool := decide (Sum.inr x ∈ S)

theorem chosen_mask {S : Finset (Vertex T)} (hs : ∀ t, Sum.inl t ∉ S) :
    chosen (mask S) = S := by
  ext v
  rcases v with t | t
  · exact iff_of_false inl_notMem_chosen (hs t)
  · simp only [inr_mem_chosen, mask, decide_eq_true_eq]

def data (a b : Fin N) (S : Finset (Vertex T)) (σ : Config T N) : T → Outcome a b :=
  outcome a b (mask S) fun t => spinProj a b (σ (.inr t))

theorem joint_insert {S : Finset (Vertex T)} {x : T} (hx : Sum.inr x ∉ S)
    (σ : Config T N) (η : T → Spin N) :
    joint (reading hab s h) Finset.univ (data a b (insert (.inr x) S) σ) η =
      quotient hab s h (spinProj a b (σ (.inr x))) (η x) *
        joint (reading hab s h) Finset.univ (data a b S σ) η := by
  let r (A : Finset (Vertex T)) (t : T) := reading hab s h t (data a b A σ t) η
  have he (A : Finset (Vertex T)) (t : T) :
      r A t = if Sum.inr t ∈ A then quotient hab s h (spinProj a b (σ (.inr t))) (η t) else 1 := by
    by_cases hm : Sum.inr t ∈ A
    · simp only [r, data, outcome, mask, hm, decide_true, reading_true, ite_true]
    · simp only [r, data, outcome, mask, hm, decide_false, reading_false, ite_false]
  change ∏ t, r (insert (.inr x) S) t = _ * ∏ t, r S t
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (r S) (Finset.mem_univ x), he, he]
  simp only [Finset.mem_insert, true_or, ite_true, ite_eq_right hx, one_mul]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun t ht => ?_)
  have hn := Finset.ne_of_mem_erase ht
  simp only [he, Finset.mem_insert, Sum.inr.injEq, hn, false_or]

variable {k : ℕ}

abbrev priorLaw (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) :=
  Expectation.prior (lattice β a b k s h)

theorem record_eq_post (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {F : (DyadicTorus k → Spin N) → ℝ} (hF : Continuous F)
    {S : Finset (Vertex (DyadicTorus k))} (hS : ∀ t, Sum.inl t ∉ S)
    (σ : Config (DyadicTorus k) N) :
    record hab (continuous_dyadicAction β a b k s h) S σ F =
      Record.post (lattice β a b k s h) (reading hab s h) Finset.univ F (data a b S σ) := by
  have he := look_eq_post hab (β := β) hs hs1 hh hh1 hF (mask S) σ
  rw [chosen_mask hS] at he
  exact he

theorem record_insert (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {F : (DyadicTorus k → Spin N) → ℝ} (hF : Continuous F)
    {S : Finset (Vertex (DyadicTorus k))} (hS : ∀ t, Sum.inl t ∉ S)
    {x : DyadicTorus k} (hx : Sum.inr x ∉ S) (σ : Config (DyadicTorus k) N) :
    let E := record hab (continuous_dyadicAction β a b k s h) S σ
    let q := signal (quotient hab s h (spinProj a b (σ (.inr x)))) x
    record hab (continuous_dyadicAction β a b k s h) (insert (.inr x) S) σ F =
      E (fun η => F η * q η) / E q := by
  let q := signal (quotient hab s h (spinProj a b (σ (.inr x)))) x
  have hc : Continuous q := continuous_signal (continuous_quotient_section hab _) x
  have hi (t) : Sum.inl t ∉ insert (.inr x) S := by simp [hS t]
  have he : 0 < evidence (lattice β a b k s h) (reading hab s h) Finset.univ (data a b S σ) := by
    have hH := continuous_dyadicAction β a b k s h
    have ht := weight_pos (S := chosen (mask S)) hab hH σ
    rw [weight_eq_evidence hab hs hs1 hh hh1] at ht
    exact pos_of_mul_pos_right ht (LeeYang.partition_pos hH).le
  dsimp only
  rw [record_eq_post hab hs hs1 hh hh1 hF hi,
    record_eq_post (F := fun η => F η * q η) hab hs hs1 hh hh1 (hF.mul hc) hS,
    record_eq_post hab hs hs1 hh hh1 hc hS]
  unfold Record.post
  rw [div_div_div_cancel_right₀ he.ne']
  simp only [evidence, moment, joint_insert hab hx, one_mul, q, Information.signal, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
