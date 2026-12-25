module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Outer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Arm

/-! The stable polynomials in the notation of the arm masses, replica/ward.md (2): two
negative windows against fixed positive labels, the case of equal positive labels, and
the same polynomials with the two signs exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open scoped ComplexConjugate
open Product

variable {I E B : Type} [Fintype I] [Fintype E] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P : Multiset (I → ℝ)} {W q p : I → ℝ} {g : B → I → ℝ}

/-- The homogeneous form of the labels `P` against two negative windows. -/
def pencil (u v : E → I) (J : E → ℝ) (i j : Fin N) (P : Multiset (I → ℝ)) (W q : I → ℝ)
    (x y : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (P.card + 1), ((P.card.choose n * table u v J i j P
    (Multiset.replicate n q + Multiset.replicate (P.card - n) W) : ℝ) : ℂ) *
      (y ^ n * x ^ (P.card - n))

theorem pencil_eq (hij : i ≠ j) (P : Multiset (I → ℝ)) (W q : I → ℝ) (x y : ℂ) :
    pencil u v J i j P W q x y = average u v J (fun σ => labels i j P 0 σ *
      outer i j ![W, q] ![x, y] σ ^ P.card) := by
  have he (σ : I → Spin N) : labels i j P 0 σ * outer i j ![W, q] ![x, y] σ ^ P.card =
      ∑ n ∈ Finset.range (P.card + 1), (P.card.choose n * (y ^ n * x ^ (P.card - n))) *
        labels i j P (Multiset.replicate n q + Multiset.replicate (P.card - n) W) σ := by
    rw [outer, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [labels, Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.map_add,
      Multiset.map_replicate, Multiset.prod_add, Multiset.prod_replicate, mul_pow]
    ring
  simp only [he]
  rw [average_sum (F := fun n σ => (P.card.choose n * (y ^ n * x ^ (P.card - n))) *
    labels i j P (Multiset.replicate n q + Multiset.replicate (P.card - n) W) σ) _ fun n _ =>
      continuous_const.mul (continuous_labels i j _ _), pencil]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [average_const_mul, average_labels hij]
  push_cast
  ring

/-- Stability of two negative windows against any positive labels. -/
theorem pencil_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hP : ∀ f ∈ P, 0 ≤ f) (hW : 0 ≤ W)
    (hq : 0 ≤ q) {x' y' : ℂ} (h : pencil u v J i j P W q x' y' ≠ 0) {x y : ℂ} (hx : 0 < x.im)
    (hy : 0 < y.im) : pencil u v J i j P W q x y ≠ 0 := by
  rw [pencil_eq hij] at h ⊢
  exact outer_ne_zero hij hJ hP (Fin.forall_fin_two.mpr ⟨hW, hq⟩)
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩) h

/-- A positive mass excludes the zero polynomial. -/
theorem pencil_of_mass (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hP : ∀ f ∈ P, 0 ≤ f) (hW : 0 ≤ W)
    (hq : 0 ≤ q) (hm : 0 < mass u v J i j W P) {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    pencil u v J i j P W q x y ≠ 0 := by
  refine pencil_ne_zero hij hJ hP hW hq (x' := 1) (y' := 0) ?_ hx hy
  rw [pencil, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    fun n _ hn => by rw [zero_pow hn, zero_mul, mul_zero]]
  have ht : table u v J i j P (Multiset.replicate P.card W) ≠ 0 := fun h => by
    rw [mass, h, zero_div] at hm
    exact hm.false
  simpa using ht

/-- The stability needed for the arm masses. -/
theorem form_stable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hW : 0 ≤ W) (hq : 0 ≤ q)
    {k : ℕ} (hA : 0 < arm u v J i j p k W) (x y : ℂ) (hx : 0 < x.im) (hy : 0 < y.im) :
    form u v J i j p k W q x y ≠ 0 := by
  have h := pencil_of_mass (P := Multiset.replicate k p) hij hJ
    (fun f hf => (Multiset.eq_of_mem_replicate hf) ▸ hp) hW hq hA hx hy
  simpa only [pencil, form, Graph.moved, Multiset.card_replicate] using h

/-- replica/ward.md (2): the arm mass of `q` against the share of one end. -/
theorem arm_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hW : 0 ≤ W) (hq : 0 ≤ q) {k : ℕ}
    (hk : 1 ≤ k) (hA : 0 < arm u v J i j p k W) :
    arm u v J i j p k q / arm u v J i j p k W ≤ share u v J i j p k W q ^ k :=
  arm_le_of_stable hij hJ hp hW hq hk hA (form_stable hij hJ hp hW hq hA)

/-- A complex combination of positive labels. -/
def inner (i j : Fin N) (g : B → I → ℝ) (y : B → ℂ) (σ : I → Spin N) : ℂ :=
  ∑ b, y b * value i j (g b) σ

/-- The two signs may be exchanged. -/
theorem average_inner (hij : i ≠ j) (P : Multiset (I → ℝ)) (g : B → I → ℝ) (y : B → ℂ) (n : ℕ) :
    average u v J (fun σ => labels i j 0 P σ * inner i j g y σ ^ n) =
      average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ n) := by
  have he (σ : I → Spin N) : labels i j 0 P σ * inner i j g y σ ^ n =
      ∑ s : Fin n → B, (∏ m, y (s m)) *
        labels i j (Finset.univ.val.map fun m => g (s m)) P σ := by
    rw [inner, Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [labels, Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.map_map,
      Function.comp_def]
    rw [mul_comm, mul_assoc]
    rfl
  simp only [he]
  rw [average_outer hij, average_sum (F := fun (s : Fin n → B) σ => (∏ m, y (s m)) *
    labels i j (Finset.univ.val.map fun m => g (s m)) P σ) _ fun s _ =>
      continuous_const.mul (continuous_labels i j _ _)]
  exact Finset.sum_congr rfl fun s _ => by
    rw [average_const_mul, average_labels hij, table_symm]

/-- The polynomial of the positive labels is stable or zero. -/
theorem inner_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hP : ∀ f ∈ P, 0 ≤ f)
    (hg : ∀ b, 0 ≤ g b) {y y' : B → ℂ} (hy : ∀ b, 0 < (y b).im)
    (h : average u v J (fun σ => labels i j 0 P σ * inner i j g y' σ ^ P.card) ≠ 0) :
    average u v J (fun σ => labels i j 0 P σ * inner i j g y σ ^ P.card) ≠ 0 := by
  rw [average_inner hij] at h ⊢
  exact outer_ne_zero hij hJ hP hg hy h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
