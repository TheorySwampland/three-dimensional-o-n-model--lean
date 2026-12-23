module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Word

/-! Every signed word separately keeps its value after a fixed number of marked chains. All ordinary windows lie below one fixed multiple of the base window, and the signs of the double marks are arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel
variable {J : Type} [Fintype J] [DecidableEq J]
variable {ι : Type} {f : Filter ι} {U : Ultrafilter ι} {A : ι → Trial J}

/-- Ordinary legs of both signs, taken in windows below C times the base window. -/
structure Sources (A : Trial J) (C : ℝ) where
  pos : List (A.I → ℝ)
  neg : List (A.I → ℝ)
  scale : 0 ≤ C
  pos_le : ∀ f ∈ pos, 0 ≤ f ∧ f ≤ C • A.w
  neg_le : ∀ f ∈ neg, 0 ≤ f ∧ f ≤ C • A.w

/-- All legs in the base window itself. -/
def Sources.base (A : Trial J) (c d : ℕ) : Sources A 1 where
  pos := .replicate c A.w
  neg := .replicate d A.w
  scale := zero_le_one
  pos_le g hg := by rw [List.eq_of_mem_replicate hg,one_smul];exact ⟨A.ordinary,le_rfl⟩
  neg_le g hg := by rw [List.eq_of_mem_replicate hg,one_smul];exact ⟨A.ordinary,le_rfl⟩

namespace Trial
variable (A : Trial J) {C : ℝ} {S P : Finset J}
/-- The normalized reading with double marks S, positive exactly on P. -/
abbrev word (s : Sources A C) (S P : Finset J) := Signed.word A.graph s.pos s.neg A.W S P

theorem falls_word (s : Sources A C) (S P : Finset J) : A.Falls (A.word s S P) :=
  ⟨continuous_word .., fun _ _ _ => word_nonneg A.double (fun g hg => (s.pos_le g hg).1)
      (fun g hg => (s.neg_le g hg).1) .., fun _ _ h => word_mono A.double
      (fun g hg => (s.pos_le g hg).1) (fun g hg => (s.neg_le g hg).1) _ _ h⟩

/-- The multiple of the joint reading with half as many chains. -/
def cost (C : ℝ) (m n : ℕ) :=
  C^(2*((m+1)/2)) * (2^n * Probe.pairing ((m+1)/2))

theorem cost_nonneg (hC : 0 ≤ C) (m n : ℕ) : 0 ≤ cost C m n :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (Probe.pairing_pos _).le)

theorem word_cost (s : Sources A C) (hP : P ⊆ S) {r : A.I → ℝ} (hr : 0 ≤ r) :
    A.word s S P r ≤ cost C (s.pos.length+s.neg.length) S.card *
      A.joint ((s.pos.length+s.neg.length+1)/2) S r := by
  rcases Nat.even_or_odd' (s.pos.length+s.neg.length) with ⟨a,ha|ha⟩
  · rw [show (s.pos.length+s.neg.length+1)/2 = a by omega,cost,
      show (s.pos.length+s.neg.length+1)/2 = a by omega]
    exact word_le A.double s.scale A.ordinary s.pos_le s.neg_le ha hP
  · rw [word,word_odd _ _ _ _ (by rw [ha];exact Nat.not_even_two_mul_add_one a)]
    exact mul_nonneg (cost_nonneg s.scale _ _) (mixed_nonneg _ A.ordinary _ A.double _ hr)

theorem word_drop (s : Sources A C) (hP : P ⊆ S) {r : A.I → ℝ} (hr : r ≤ 1) :
    A.word s S P 1 - A.word s S P r ≤ cost C (s.pos.length+s.neg.length) S.card *
      (A.joint ((s.pos.length+s.neg.length+1)/2) S 1 -
        A.joint ((s.pos.length+s.neg.length+1)/2) S r) := by
  rcases Nat.even_or_odd' (s.pos.length+s.neg.length) with ⟨a,ha|ha⟩
  · rw [show (s.pos.length+s.neg.length+1)/2 = a by omega,cost,
      show (s.pos.length+s.neg.length+1)/2 = a by omega]
    exact word_loss_le A.double s.scale A.ordinary s.pos_le s.neg_le ha hP hr
  · have ho : ¬ Even (s.pos.length+s.neg.length) := by
      rw [ha];exact Nat.not_even_two_mul_add_one a
    rw [word,word_odd _ _ _ _ ho,word_odd _ _ _ _ ho,sub_self]
    exact mul_nonneg (cost_nonneg s.scale _ _)
      (sub_nonneg.mpr (mixed_mono _ A.ordinary _ A.double _ hr))

omit [Fintype J] [DecidableEq J] in
/-- The marked integral is the full product up to the loss. -/
theorem marked_eq {F : (A.I → ℝ) → ℝ} (h : A.Falls F) (k : ℕ) (V : Finset J) :
    (∫ r, A.product V r * F r ∂A.law k) = A.moment k V * F 1 - A.loss k V F := by
  have ha := Marks.ensemble_integrable A.graph A.ordinary k (Marks.total_cont A.W V 1)
  have hb : Integrable (fun r => A.product V r * F r) (A.law k) :=
    Marks.ensemble_integrable _ A.ordinary _ ((Marks.total_cont ..).mul h.cont)
  rw [loss]
  simp_rw [mul_sub]
  rw [integral_sub (ha.mul_const _) hb,integral_mul_const]
  exact (sub_sub_cancel (A.moment k V * F 1) _).symm
end Trial

variable {C : ℝ} {m : ℕ} {s : ∀ i, Sources (A i) C} {S P : Finset J}

/-- Losses of a signed word vanish after k chains carrying the marks V. -/
theorem Sequence.word_loss (h : Sequence A f) (hm : ∀ i, (s i).pos.length+(s i).neg.length = m)
    (hP : P ⊆ S) (k : ℕ) (V : Finset J) :
    Tendsto (fun i => (A i).loss k V ((A i).word (s i) S P)) f (𝓝 0) :=
  h.dominated (fun i => (A i).falls_word (s i) S P) (C := Trial.cost C m S.card)
    (a := (m+1)/2) (S := S)
    (fun i r _ hr => by simpa only [hm i] using (A i).word_drop (s i) hP hr) k V

/-- After the marked chains the word may be read at the original radii. -/
theorem Sequence.word_marked (h : Sequence A f)
    (hm : ∀ i, (s i).pos.length+(s i).neg.length = m) (hP : P ⊆ S) (k : ℕ) (V : Finset J) :
    Tendsto (fun i => (∫ r, (A i).product V r * (A i).word (s i) S P r ∂(A i).law k) -
      (A i).moment k V * (A i).word (s i) S P 1) f (𝓝 0) := by
  have he := (h.word_loss (s := s) hm hP k V).neg
  rw [neg_zero] at he
  refine he.congr fun i => ?_
  rw [(A i).marked_eq ((A i).falls_word (s i) S P),sub_sub_cancel_left]

theorem Sequence.word_bound (h : Sequence A f)
    (hm : ∀ i, (s i).pos.length+(s i).neg.length = m) (hC : 0 ≤ C) (hP : P ⊆ S) :
    ∃ B : ℝ, ∀ᶠ i in f, 0 ≤ (A i).word (s i) S P 1 ∧ (A i).word (s i) S P 1 ≤ B := by
  obtain ⟨B,_,hB⟩ := h.joint_bound ((m+1)/2) S
  refine ⟨Trial.cost C m S.card * B,hB.mono fun i hi =>
    ⟨((A i).falls_word (s i) S P).nonneg 1 zero_le_one le_rfl,?_⟩⟩
  have hw := (A i).word_cost (s i) hP zero_le_one
  rw [hm i] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hi (Trial.cost_nonneg hC _ _))

/-- Along an ultrafilter each signed word has a finite limit. -/
theorem Sequence.word_limit (h : Sequence A U)
    (hm : ∀ i, (s i).pos.length+(s i).neg.length = m) (hC : 0 ≤ C) (hP : P ⊆ S) :
    ∃ x : ℝ, 0 ≤ x ∧ Tendsto (fun i => (A i).word (s i) S P 1) U (𝓝 x) := by
  obtain ⟨B,hB⟩ := h.word_bound (s := s) hm hC hP
  obtain ⟨x,hx⟩ := Separation.bounded_limit U hB
  exact ⟨x,ge_of_tendsto hx (hB.mono fun _ h => h.1),hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
