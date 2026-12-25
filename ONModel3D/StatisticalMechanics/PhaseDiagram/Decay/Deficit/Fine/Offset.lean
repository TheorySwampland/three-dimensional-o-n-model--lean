module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Local
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Vanish

/-! Writing a high row as a signed sum of even shifts, slow/fine.md, before (6).
The translates of all monomials of total degree below the order are killed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MvPolynomial

variable {o : Site} {d k : ℕ} {b : ℝ} {H : Site → Site → ℝ}

theorem Local.offset (h : Local o d b H) {x z : Site} (hz : H x (x + z) ≠ 0) (c : Fin 3) :
    Even (z c) ∧ |z c| < (d:ℤ) := by
  have hy := h.support _ _ hz
  have hp := cell_parity hy c
  have hd := cell_dist hy c
  rw [Pi.add_apply] at hp hd
  rw [add_sub_cancel_left] at hd
  rw [Int.even_iff]
  omega

/-- Changing variables from the row entries to offsets about the base point. -/
theorem Local.sum_offset (h : Local o d b H) (x : Site) (f : Site → ℝ) :
    ∑ z ∈ Table.Smooth.box d, H x (x + z) * f z =
      ∑ y ∈ cell o d x, H x y * f (y - x) := by
  have hs : (cell o d x).image (· - x) ⊆ Table.Smooth.box d := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun c => mem_Icc.mpr (_root_.abs_le.mp (cell_dist hy c).le)
  rw [← sum_subset hs, sum_image (fun a _ b _ he => sub_left_inj.mp he)]
  · simp
  · intro z _ hz
    have h0 : H x (x + z) = 0 := by
      by_contra hn
      exact hz (mem_image.mpr ⟨x + z,h.support _ _ hn,add_sub_cancel_left _ _⟩)
    rw [h0,zero_mul]

/-- Evaluate a polynomial against a signed sum by testing only its monomials. -/
theorem sum_eval_zero (S : Finset Site) (w : Site → ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (h : ∀ e ∈ P.support, ∑ y ∈ S, w y * ∏ c, (y c : ℝ) ^ e c = 0) :
    ∑ y ∈ S, w y * eval (fun c => (y c : ℝ)) P = 0 := by
  simp only [eval_eq, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  rw [sum_congr rfl fun y _ => mul_left_comm _ _ _, ← mul_sum]
  refine mul_eq_zero_of_right _ (Eq.trans ?_ (h e he))
  refine sum_congr rfl fun y _ => congrArg _ ?_
  exact prod_subset (subset_univ _) fun c _ hc => by rw [Finsupp.notMem_support_iff.mp hc,pow_zero]

theorem High.kill_eval (h : High o d k b H) (x : Site) (P : MvPolynomial (Fin 3) ℝ)
    (hP : ∀ c, P.degreeOf c < k) :
    ∑ y ∈ cell o d x, H x y * eval (fun c => (y c : ℝ)) P = 0 :=
  sum_eval_zero _ _ P fun e he => h.kill x e fun c => (monomial_le_degreeOf c he).trans_lt (hP c)

/-- The moment equations in coordinates relative to the base point. -/
theorem High.kill_shift (h : High o d k b H) (x : Site) (e : Fin 3 → ℕ)
    (he : ∑ c, e c < k) :
    ∑ z ∈ Table.Smooth.box d, H x (x + z) * ∏ c, (z c : ℝ) ^ e c = 0 := by
  let P : MvPolynomial (Fin 3) ℝ := ∏ c, (X c - C (x c : ℝ)) ^ e c
  have hp : P.totalDegree < k := by
    refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) he
    refine sum_le_sum fun c _ => (totalDegree_pow _ _).trans ?_
    have ht : (X c - C (x c : ℝ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide)
    exact (Nat.mul_le_mul_left _ ht).trans (by simp)
  rw [h.toLocal.sum_offset]
  simpa only [P, map_prod, map_pow, map_sub, eval_X, eval_C, Pi.sub_apply, Int.cast_sub]
    using h.kill_eval x P fun c => (degreeOf_le_totalDegree P c).trans_lt hp

/-- The row is admissible for separated cancellation at scale `d`. -/
theorem High.cancels (h : High o d k b H) (x : Site) :
    Source.Cancels d k (1+b) (fun z => H x (x + z)) := by
  constructor
  · have hi : Set.InjOn (x + ·) (↑(Table.Smooth.box d) : Set Site) :=
      fun _ _ _ _ he => add_left_cancel he
    simpa only [sum_image hi] using h.toLocal.row_le x ((Table.Smooth.box d).image (x + ·))
  · intro P hP
    refine sum_eval_zero _ _ P fun e he => h.kill_shift x e ?_
    have he' := (le_totalDegree he).trans_lt hP
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at he'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
