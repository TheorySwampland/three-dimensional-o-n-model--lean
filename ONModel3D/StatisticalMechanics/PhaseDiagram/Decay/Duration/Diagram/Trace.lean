module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Wick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact

/-! The Wick sum corrected for the possibility of a pair of double labels with no
ordinary labels attached. In the coefficient of degree two the correction must be kept
separate from the Wick terms, including their signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {W : ι → ι → ℝ}
  {u v : ι} {S T : Finset ι}

theorem seats_one (hW : ∀ a b, W a b = W b a) (h0 : W u u = 0) :
    seatSum W {u} {u} = 0 := by
  have hm : extra u ∈ seats {u} {u} := by simp [extra, mem_seats]
  rw [seatSum, pairSum_expand (fun _ _ => hW _ _) _ hm, (erase_seat _ _ _).2,
    sum_seats, sum_singleton]
  simp [h0, extra]

theorem seats_two (hW : ∀ a b, W a b = W b a) (h0 : ∀ a, W a a = 0) (hne : u ≠ v) :
    seatSum W {u, v} {u, v} = 2 * W u v ^ 2 := by
  have h1 : ({u, v} : Finset ι).erase u = {v} := erase_insert (by simpa using hne)
  have h2 : ({u, v} : Finset ι).erase v = {u} := by rw [pair_comm, erase_insert (by simpa using hne.symm)]
  rw [seatSum_pair hW _ hne, sum_pair hne, h1, h2, sum_singleton, sum_singleton,
    pairSum_expand hW _ (mem_insert_self u {v}), h1, sum_singleton]
  simp only [erase_singleton, pairSum_empty, h0, hW v u]
  ring

/-- The corrected contraction formula. -/
def contraction (W : ι → ι → ℝ) (c : ℝ) (E : Finset ι → ℝ) (S T : Finset ι) : ℝ :=
  (c / 2) ^ T.card * seatSum W S T + E T * pairSum W (S \ T)

theorem contraction_step (hW : ∀ a b, W a b = W b a) (c : ℝ) {E : Finset ι → ℝ}
    (hE : ∀ l ∈ T, E (T.erase l) = 0) (hT : T ⊆ S) (hu : u ∈ S \ T) :
    contraction W c E S T =
      ∑ v ∈ (S \ T).erase u, W u v * contraction W c E ((S.erase u).erase v) T +
        c * ∑ v ∈ T, W u v * contraction W c E (S.erase u) (T.erase v) := by
  rw [contraction, seatSum_pull hW hT hu, pairSum_expand hW _ hu]
  have h1 (v : ι) : (S.erase u).erase v \ T = ((S \ T).erase u).erase v := by
    ext
    simp
    tauto
  have h2 (v) (hv : v ∈ T) :
      c * (W u v * contraction W c E (S.erase u) (T.erase v)) =
        (c / 2) ^ T.card * (2 * (W u v * seatSum W (S.erase u) (T.erase v))) := by
    rw [contraction, hE v hv, zero_mul, add_zero, ← card_erase_add_one hv, pow_succ]
    ring
  conv_rhs => rw [mul_sum, sum_congr rfl h2]
  rw [mul_add, add_right_comm]
  simp only [contraction, h1, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

end

/-- The residual double-label reading in the units of the state. -/
def correction (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (D : Finset (Fin n)) : ℝ :=
  word i j ν R f (fun k => corner R (p k)) D D -
    (Chain.coefficient i j ν R / 2) ^ D.card * seatSum (edge i f p) D D

theorem correction_zero (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (p : Fin n → Space) (hu : ∀ l ∈ D, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (hd : D.card ≤ 1) : correction i j ν R f p D = 0 := by
  rcases Nat.eq_zero_or_pos D.card with he | he
  · obtain rfl := card_eq_zero.mp he
    rw [correction, word_empty, card_empty, pow_zero, seatSum_single edge_comm, pairSum_empty]
    ring
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
    rw [correction, seats_one edge_comm (by simp [edge]), mul_zero, sub_zero, word,
      read_one h hij _ (hu v (mem_singleton_self v)), zero_div]

theorem correction_base (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (D : Finset (Fin n)) :
    word i j ν R f (fun k => corner R (p k)) D D =
      contraction (edge i f p) (Chain.coefficient i j ν R) (correction i j ν R f p) D D := by
  rw [contraction, Finset.sdiff_self, pairSum_empty, correction]
  ring

/-- No pointwise lower bound on the residual is used. -/
theorem correction_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hP : Chain.Pinch i j ν)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1) (hp : Apart p)
    {B : ℝ} (hB : ∀ᶠ R in atTop, ‖Chain.coefficient i j ν R‖ ≤ B)
    {u v : Fin n} (hne : u ≠ v) (hw : edge i f p u v ≤ 1) :
    ∀ᶠ R in atTop, |correction i j ν R f p {u, v}| ≤ B ^ 2 + 1 := by
  have hn : p u ≠ p v := fun e => hp u v hne 0 (by rw [e])
  filter_upwards [hB, word_two h hij hP p hne hn (fun l _ => hf l) one_pos] with R hR ht
  rw [Real.norm_eq_abs] at hR
  have hw' := edge_nonneg (i := i) (p := p) (fun l => (hf l).le) u v
  have h1 : Chain.coefficient i j ν R ^ 2 * edge i f p u v ^ 2 ≤ B ^ 2 := by
    refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hw' hw)).trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hR _
  have h2 := word_nonneg h hij (fun l => (hf l).le)
    ((Growth.profile h hij).double_pos R).le (fun l => corner R (p l)) {u, v} {u, v}
  change _ ≤ Chain.coefficient i j ν R ^ 2 * edge i f p u v ^ 2 + 1 at ht
  rw [correction, card_pair hne, seats_two edge_comm (fun k => by simp [edge]) hne, abs_le]
  have h3 : 0 ≤ Chain.coefficient i j ν R ^ 2 * edge i f p u v ^ 2 := by positivity
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
