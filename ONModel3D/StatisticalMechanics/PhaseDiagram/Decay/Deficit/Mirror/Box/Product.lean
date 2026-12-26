module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Bound

/-! The independent sum of the code weights and the absolute bound for a connected coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

open MeasureTheory Table.Partition
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)} {M : ℕ} {C Y : ℝ}

theorem sample_product {ι V : Type} [Fintype ι] [DecidableEq ι] [Zero V] (U : ι → Finset V)
    (S : Finset ι) (F : ι → V → ℝ) :
    ∑ z ∈ sample U S, ∏ i ∈ S, F i (z i) = ∏ i ∈ S, ∑ v ∈ U i, F i v := by
  let G := fun i v => if i ∈ S then F i v else 1
  let T := fun i => if i ∈ S then U i else {0}
  calc
    _ = ∑ z ∈ Fintype.piFinset T, ∏ i, G i (z i) := by
      refine sum_congr rfl fun z _ => ?_
      have h : ∏ i ∈ S, G i (z i) = ∏ i, G i (z i) :=
        prod_subset (subset_univ _) fun i _ hi => ite_eq_right hi
      exact (prod_congr rfl fun i hi => (ite_eq_left hi).symm).trans h
    _ = ∏ i, ∑ v ∈ T i, G i v := (prod_univ_sum T G).symm
    _ = _ := by
      symm
      refine Eq.trans ?_ (prod_subset (subset_univ S) (fun i _ hi => ?_))
      · exact prod_congr rfl fun i hi => by simp [T, G, hi]
      · simp [T, G, hi]

/-- Distribute a constant across the labels carrying a given property. -/
theorem marked_prod {ι : Type} [DecidableEq ι] (S T : Finset ι) (c : ℝ) :
    ∏ i ∈ S, (if i ∈ T then c else 1) = c ^ #(S ∩ T) := by
  rw [← prod_filter, show S.filter (· ∈ T) = S ∩ T by ext; simp, prod_const]

theorem collect (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (F : (Tag f n → Mark) → ℝ) {P : ℝ}
    (hb : ∀ u ∈ sample (options A K R W) D, ∀ Z, Fiber A K W r D u Z →
      ∑ z ∈ Z, |F z| ≤ P) :
    |∑ z ∈ sample (A.domain K r) D, (∏ a ∈ D, A.coeff r a (z a)) * F z| ≤
      (∏ a ∈ D, ∑ m ∈ options A K R W a, envelope A b r a m.2) * P := by
  let w := fun z : Tag f n → Mark => ∏ a ∈ D, A.coeff r a (z a)
  let Z := (sample (A.domain K r) D).filter fun z => w z ≠ 0
  have hx : ∀ z ∈ Z, code A.p W D z ∈ sample (options A K R W) D := fun z hz =>
    code_mem h hW (mem_filter.1 hz).1 (mem_filter.1 hz).2
  have hs : ∑ z ∈ Z, w z * F z = ∑ z ∈ sample (A.domain K r) D, w z * F z := by
    refine sum_subset (filter_subset _ _) fun z hz hn => ?_
    have hz₀ : w z = 0 := by_contra fun hn' => hn (mem_filter.2 ⟨hz,hn'⟩)
    rw [hz₀, zero_mul]
  rw [← hs, ← sum_fiberwise_of_maps_to hx,
    ← sample_product (options A K R W) D (fun a m => envelope A b r a m.2), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  have hf : Fiber A K W r D u (Z.filter fun z => code A.p W D z = u) :=
    ⟨fun _ hz => (mem_filter.1 (mem_filter.1 hz).1).1, fun _ hz => (mem_filter.1 hz).2⟩
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hb u hu _ hf) (prod_nonneg fun _ _ => envelope_nonneg A (zero_le_one.trans h.shift.one_le) r _ _)))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (weight_le h (hf.fixed _ hz) r) (abs_nonneg _)

/-- The position and weight cost of one label, including its coarse volume when applicable. -/
def budget (A : Layout B f) (K R W : ℕ) (b : ℝ) (r : Fin n → Fin B) (a : Tag f n) : ℝ :=
  #(grid (height A R W a) (span R W)) *
    ((∑ y ∈ extras A K a, envelope A b r a y) *
      if a ∈ shifted f n then Mixed.volume W else 1)

theorem budget_nonneg (h : A.Good g W R k K ε b) (r : Fin n → Fin B) (a : Tag f n) :
    0 ≤ budget A K R W b r a := by
  unfold budget
  refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (sum_nonneg fun _ _ => envelope_nonneg _ (zero_le_one.trans h.shift.one_le) _ _ _) ?_)
  split
  · exact volume_nonneg W
  · exact zero_le_one

theorem budget_prod (A : Layout B f) (K R W : ℕ) (b : ℝ) (r : Fin n → Fin B) (D : Finset (Tag f n)) :
    ∏ a ∈ D, budget A K R W b r a =
      (∏ a ∈ D, ∑ m ∈ options A K R W a, envelope A b r a m.2) *
        Mixed.volume W ^ #(D ∩ shifted f n) := by
  rw [← marked_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  simp only [budget, options, sum_product, sum_const, nsmul_eq_mul, mul_assoc]

theorem basic (h : A.Good g W R k K ε b) (hI : Block.Input i j ν M W g C Y)
    (r : Fin n → Fin B) (hd : 2 * #D ≤ M) :
    |A.block i j ν R K r D| ≤ (∏ a ∈ D, budget A K R W b r a) *
      (((2 * #D : ℕ) : ℝ)^2 * (rate M W C Y / unit i j ν R)) ^ #D := by
  refine (collect h hI.w r (fun z => connected i j ν R A.p (A.w ∘ r) z D) (D := D)
    (fun _ _ _ hf => hf.connected_sum h hI hd)).trans_eq ?_
  rw [budget_prod, mul_assoc, mul_comm (Mixed.volume _ ^ _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
