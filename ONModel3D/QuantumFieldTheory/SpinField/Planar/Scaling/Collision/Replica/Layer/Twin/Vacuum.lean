module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Row

/-! At a single level we treat the reflected and original fields as
two separate layers with the same units and cost. The vacuum bound
then pays a quadratic error before taking the product over levels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge mirrorDose mirrorDose_apply)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State}

private theorem pair_interior {g : Bool → Dose} {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hs : u ≤ 1/8) (hp : ∀ l, 0 ≤ g l)
    (ht : ∀ l, ∑ x ∈ (g l).support, g l x * a * b ≤ u)
    (hr : ∀ x, total g Finset.univ x ≠ 0 → ∀ l,
      ∑ y ∈ (g l).support, edge ν x y * g l y ≤ u)
    (hd : ∀ l n, l ≠ n → ∀ x, g l x ≠ 0 → g n x = 0)
    (he : ∀ l n, l ≠ n → ∀ x y, g l x ≠ 0 → g n y ≠ 0 → edge ν x y ≤ a * b / 4) :
    Interior ν g (fun _ => a) (fun _ => b) (fun _ => u) := by
  have row (x) (hx : total g Finset.univ x ≠ 0) (c : Site → ℝ)
      (hc : c ∈ ({fun _ => a, fun _ => b} : Set (Site → ℝ))) (l : Bool) :
      ∑ y ∈ (g l).support, edge ν x y * g l y * c y ≤ u * c x := by
    rcases Set.mem_insert_iff.mp hc with rfl | heq
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr x hx l) ha.le
    obtain rfl := Set.mem_singleton_iff.mp heq
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x hx l) hb.le
  refine ⟨hp, fun _ => ha, fun _ => hb, fun _ => hu, ht, ?_, row, hd, he⟩
  intro x hx c hc
  have hcx : 0 ≤ c x := by
    rcases Set.mem_insert_iff.mp hc with rfl | heq
    · exact ha.le
    obtain rfl := Set.mem_singleton_iff.mp heq
    exact hb.le
  rw [sum_total_row, Fintype.sum_bool]
  refine (add_le_add (row x hx c hc true) (row x hx c hc false)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs]) hcx

variable {K : Type} [Fintype K] {i : Fin 3} {k : ℤ}
    {f : K → Dose} {A T η : ℝ} {B m : K → ℝ}

private theorem dose_squares (hm : 0 ≤ m) (ht : ∑ j, m j ≤ T) (s : Finset K) :
    ∑ j ∈ s, 4 * (2 * m j) ^ 2 ≤ 4 * (2 * T) ^ 2 := by
  have hs : ∑ j ∈ s, m j ≤ T :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => hm j)).trans ht
  have hn (j : K) (_ : j ∈ s) : 0 ≤ 2 * m j := mul_nonneg zero_le_two (hm j)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_sq_le_sq_sum_of_nonneg hn).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hn)
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs zero_le_two) _)) (by norm_num)

variable [LinearOrder K]

theorem Ordered.twin_mass (h : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Across ν i k f A B) (j : K) :
    Free.mass ν (twin i k f j) ≤ Real.exp (4 * (2 * m j) ^ 2) * Free.mass ν (f j) ^ 2 := by
  let g : Bool → Dose := fun l => if l then mirrorDose i k (f j) else f j
  have ht : Layer.total g Finset.univ = twin i k f j := by
    rw [Layer.total, Fintype.sum_bool]
    rfl
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  have row (x : Site) (hx : twin i k f j x ≠ 0) :
      ∑ y ∈ (f j).support, edge ν x y * f j y ≤ m j :=
    ((twin_ne_iff h.pos i k j x).mp hx).elim (h.across_row ha j x) (h.row j x)
  have apart (x y : Site) (hx : mirrorDose i k (f j) x ≠ 0) (hy : f j y ≠ 0) :
      edge ν x y ≤ A * B j / 4 := by
    rw [mirrorDose_apply] at hx
    simpa only [hi x] using ha.apart j j _ _ hx hy
  have H : Interior ν g (fun _ => A) (fun _ => B j) (fun _ => m j) := by
    refine pair_interior h.ha (h.hb j) (h.hm j) (h.small j) ?_ ?_ ?_ ?_ ?_
    · rintro (_ | _)
      · exact h.pos j
      intro x
      change 0 ≤ mirrorDose i k (f j) x
      rw [mirrorDose_apply]
      exact h.pos j _
    · rintro (_ | _)
      · exact h.total j
      simpa only [g, ite_true, mirror_sum] using h.total j
    · intro x hx l
      rw [ht] at hx
      cases l
      · exact row x hx
      change ∑ y ∈ (mirrorDose i k (f j)).support, edge ν x y * mirrorDose i k (f j) y ≤ m j
      rw [mirror_row hν]
      apply row
      rw [twin_apply, hi x, add_comm]
      rwa [twin_apply] at hx
    · intro l n hln x hx
      cases l <;> cases n <;> try contradiction
      · change mirrorDose i k (f j) x = 0
        rw [mirrorDose_apply]
        exact ha.disjoint j j x hx
      · change mirrorDose i k (f j) x ≠ 0 at hx
        rw [mirrorDose_apply] at hx
        exact by_contra fun hy => hx (ha.disjoint j j x hy)
    · intro l n hln x y hx hy
      cases l <;> cases n <;> try contradiction
      · rw [edge_comm hν]
        exact apart y x hy hx
      · exact apart x y hx hy
  have hv := (H.family hν le_rfl).vacuum_le hν Finset.univ
  rw [ht, Fintype.sum_bool, ← two_mul, vacuum, Fintype.prod_bool] at hv
  simpa only [g, ite_true, Bool.false_eq_true, ite_false, Free.mass_mirror hν, sq] using hv

theorem Ordered.twin_vacuum (h : Ordered ν |f| A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Across ν i k |f| A B) (hf : Signed f) (s : Finset K) :
    vacuum ν (twin i k f) s ≤ Real.exp (4 * (2 * T) ^ 2) * vacuum ν f s ^ 2 := by
  rw [← vacuum_abs hν (hf.twin i k) s, twin_abs i k hf, ← vacuum_abs hν hf s]
  calc
    _ ≤ ∏ j ∈ s, Real.exp (4 * (2 * m j) ^ 2) * Free.mass ν (|f| j) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => (Free.mass_pos ν _).le) (fun j _ => h.twin_mass hν ha j)
    _ = Real.exp (∑ j ∈ s, 4 * (2 * m j) ^ 2) * vacuum ν |f| s ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Real.exp_sum, vacuum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (dose_squares h.hm h.bound s))
      (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
