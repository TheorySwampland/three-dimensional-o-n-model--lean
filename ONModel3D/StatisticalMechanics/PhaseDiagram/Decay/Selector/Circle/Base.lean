module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Limit

/-! Words with double labels only, at one or two sites. A single null double label has mean
zero, and for two of them only the bilinear product of the directions enters, so the bound of
the planar pair `Chain.Pinch` holds for all directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology ComplexConjugate
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f g : Fin n → Fin N → ℝ} {v w : Fin n}

theorem skew_self (h : ∑ a ∈ Finset.univ.erase i, f v a ^ 2 = 1) : skew i (f v) (f v) = 0 := by
  rw [skew, sub_eq_zero, ← h]
  exact Finset.sum_congr rfl fun a _ => sq _

theorem skew_comm (i : Fin N) (a b : Fin N → ℝ) : skew i a b = skew i b a := by
  simp only [skew, mul_comm]

/-- Double labels only, on a torus. -/
theorem tour_pack_movers (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (S : Finset (Fin n)) :
    tour_pack h i j k f x S S = ∑ σ ∈ movers S, (∏ v ∈ S, skew i (f v) (f (σ v))) *
      (tour Prod.fst (torusTarget (dyadicProjection k)) (strength h k) i j
        (fun l => dyadicProjection k (x l)) none S σ 1 /
          (Graph.Bridge.vacancy (Graph.Bridge.graph Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
            (strength h k)) i j 1).toReal) := by
  have h1 := mom_pack (u := Prod.fst) (v := torusTarget (dyadicProjection k)) hij (strength h k)
    (fun k l => null_dot i (f k) (f l)) (fun l => dyadicProjection k (x l)) S S
  have h2 : legs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) S *
      legs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) S =
        pairs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) S := by
    simp only [legs, pairs, sq, Finset.prod_mul_distrib]
  rw [h2, mom_movers hij (strength h k)] at h1
  simp only [lace_null] at h1
  rw [← Complex.ofReal_inj]
  refine h1.symm.trans ?_
  push_cast
  rfl

/-- One double label has mean zero. -/
theorem read_one (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Fin n → Site)
    (hv : ∑ a ∈ Finset.univ.erase i, f v a ^ 2 = 1) :
    (read ν (fun k => null i (f k)) x {v} {v}).re = 0 := by
  refine tendsto_nhds_unique (tendsto_pack h hij f x {v} {v}) ?_
  refine tendsto_const_nhds.congr fun k => ?_
  rw [tour_pack_movers h hij]
  refine (Finset.sum_eq_zero fun σ hσ => ?_).symm
  have h1 : σ v = v := Finset.mem_singleton.mp (mover_mem hσ (Finset.mem_singleton_self v))
  rw [Finset.prod_singleton, h1, skew_self hv, zero_mul]

/-- For two double labels only the product of the directions enters. -/
theorem read_two (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Fin n → Site) (hvw : v ≠ w)
    (hf : ∀ l ∈ ({v, w} : Finset (Fin n)), ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1)
    (hg : ∀ l ∈ ({v, w} : Finset (Fin n)), ∑ a ∈ Finset.univ.erase i, g l a ^ 2 = 1) :
    skew i (g v) (g w) ^ 2 * (read ν (fun k => null i (f k)) x {v, w} {v, w}).re =
      skew i (f v) (f w) ^ 2 * (read ν (fun k => null i (g k)) x {v, w} {v, w}).re := by
  refine tendsto_nhds_unique ((tendsto_pack h hij f x {v, w} {v, w}).const_mul _)
    (((tendsto_pack h hij g x {v, w} {v, w}).const_mul _).congr fun k => ?_)
  have hl {f : Fin n → Fin N → ℝ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ movers ({v, w} : Finset (Fin n)))
      (hf : ∀ l ∈ ({v, w} : Finset (Fin n)), ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) :
      ∏ l ∈ ({v, w} : Finset (Fin n)), skew i (f l) (f (σ l)) =
        if σ v = v then 0 else skew i (f v) (f w) ^ 2 := by
    rw [Finset.prod_pair hvw]
    have h1 := mover_mem hσ (Finset.mem_insert_self v {w})
    have h2 := mover_mem hσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    split_ifs with h3
    · rw [h3, skew_self (hf v (Finset.mem_insert_self v {w})), zero_mul]
    · have h4 : σ v = w := by simpa [h3] using h1
      have h5 : σ w = v := by
        rcases Finset.mem_insert.mp h2 with h5 | h5
        · exact h5
        · exact absurd (σ.injective (h4.trans (Finset.mem_singleton.mp h5).symm)) hvw
      rw [h4, h5, skew_comm i (f w), sq]
  rw [tour_pack_movers h hij, tour_pack_movers h hij, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [hl hσ hf, hl hσ hg]
  split_ifs <;> ring

theorem look_coord (hij : i ≠ j) (x : Site) (σ : SpinConfiguration N) :
    look (null i (Pi.single j 1)) x σ = coord i j (σ x) ∧
      look (null i (Pi.single j (-1))) x σ = conj (coord i j (σ x)) := by
  have h1 (c : ℝ) : look (null i (Pi.single j c)) x σ =
      ((σ x).val i : ℂ) + Complex.I * c * (σ x).val j := by
    rw [look, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
        fun a ha haj => by
          simp only [null, ite_eq_right (Finset.ne_of_mem_erase ha), Pi.single_eq_of_ne haj]
          simp]
    simp [null, hij.symm]
  constructor
  · rw [h1, coord]
    push_cast
    ring
  · rw [h1, coord]
    simp

/-- The bound for two double labels at different points. -/
theorem word_two (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : Chain.Pinch i j ν)
    (p : Fin n → Space) (hvw : v ≠ w) (hpq : p v ≠ p w)
    (hf : ∀ l ∈ ({v, w} : Finset (Fin n)), ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, word i j ν R f (fun l => corner R (p l)) {v, w} {v, w} ≤
      Chain.coefficient i j ν R ^ 2 * (skew i (f v) (f w) * ‖p v - p w‖⁻¹) ^ 2 + η := by
  let g : Fin n → Fin N → ℝ := fun l => if l = v then Pi.single j 1 else Pi.single j (-1)
  have hs (c : ℝ) (hc : c ^ 2 = 1) : ∑ a ∈ Finset.univ.erase i, (Pi.single j c : Fin N → ℝ) a ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      fun a _ haj => by rw [Pi.single_eq_of_ne haj, zero_pow two_ne_zero], Pi.single_eq_same, hc]
  have hg : ∀ l ∈ ({v, w} : Finset (Fin n)), ∑ a ∈ Finset.univ.erase i, g l a ^ 2 = 1 := fun l _ => by
    by_cases hl : l = v
    · simp only [g, ite_eq_left hl]
      exact hs 1 (by norm_num)
    · simp only [g, ite_eq_right hl]
      exact hs (-1) (by norm_num)
  have hg2 : skew i (g v) (g w) = 2 := by
    simp only [g, ite_true, ite_eq_right hvw.symm, skew]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      fun a _ haj => by rw [Pi.single_eq_of_ne haj, zero_mul], Pi.single_eq_same, Pi.single_eq_same]
    norm_num
  have hr (R : ℕ) : Chain.read i j ν [.pole true (p v), .pole false (p w)] R =
      (read ν (fun k => null i (g k)) (fun l => corner R (p l)) {v, w} {v, w}).re /
        double i j ν R ^ 2 := by
    have h1 : ∫ σ, Chain.value i j ν R [.pole true (corner R (p v)), .pole false (corner R (p w))] σ
        ∂ν.toMeasure = read ν (fun k => null i (g k)) (fun l => corner R (p l)) {v, w} {v, w} /
          ((double i j ν R ^ 2 : ℝ) : ℂ) := by
      rw [read, ← integral_div]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [Chain.value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Chain.Atom.value, Chain.signed, ite_true, Bool.false_eq_true, ite_false,
        Finset.prod_pair hvw, g, ite_eq_right hvw.symm, (look_coord hij _ σ).1,
        (look_coord hij _ σ).2, map_pow]
      push_cast
      ring
    rw [Chain.read, Chain.mean]
    simp only [List.map_cons, List.map_nil, Chain.Piece.atom]
    rw [h1, Complex.div_ofReal_re]
  have hη' : 0 < η / (skew i (f v) (f w) ^ 2 / 4 + 1) := by positivity
  filter_upwards [hp (p v) (p w) hpq _ hη'] with R hR
  have h2 := read_two (f := f) (g := g) h hij (fun l => corner R (p l)) hvw hf hg
  rw [hg2] at h2
  have h3 := hR.2
  rw [hr] at h3
  have h4 : word i j ν R f (fun l => corner R (p l)) {v, w} {v, w} = skew i (f v) (f w) ^ 2 / 4 *
      ((read ν (fun k => null i (g k)) (fun l => corner R (p l)) {v, w} {v, w}).re /
        double i j ν R ^ 2) := by
    rw [word, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, Finset.card_pair hvw]
    linear_combination (1 / 4 / double i j ν R ^ 2) * h2
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h5 : skew i (f v) (f w) ^ 2 / 4 * (η / (skew i (f v) (f w) ^ 2 / 4 + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (skew i (f v) (f w))]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
