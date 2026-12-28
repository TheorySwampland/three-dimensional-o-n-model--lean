module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope
public import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform square bounds for moving magnetic pairs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion

namespace TwoPointRow

variable {n : ℕ} {p M : ℝ}

private theorem sq_kernel (p : ℝ) (u : Point 2) :
    (‖u‖ ^ (-p)) ^ 2 = ‖u‖ ^ (-(2*p)) := by
  rw [← Real.rpow_mul_natCast (norm_nonneg _) _ 2, Nat.cast_two, neg_mul, mul_comm p]

theorem vertex_sq_le (p : ℝ) (v x : Point 2) (y : Config 2 n) (i : Fin n) :
    twoVertex p v x y i ^ 2 ≤ ((n+3 : ℕ):ℝ) * twoVertex (2*p) v x y i := by
  let w : Fin (n+3) → ℝ :=
    Fin.cons 1 (Fin.cons (‖y i - (x+v)‖ ^ (-p))
      (Fin.cons (‖y i - (x-v)‖ ^ (-p)) fun j => if i < j then ‖y i - y j‖ ^ (-p) else 0))
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
  simpa only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fintype.card_fin,
    Finset.card_univ, one_pow, ite_pow, zero_pow (by decide : 2 ≠ 0), sq_kernel,
    twoVertex, Finset.sum_filter, add_assoc] using hs

theorem product_sq_le (p : ℝ) (v : Point 2) (z : Config 2 (n+1)) :
    product p v z ^ 2 ≤ ((n+3 : ℕ):ℝ)^n * product (2*p) v z := by
  unfold product
  rw [← Finset.prod_pow, ← Fin.prod_const n, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => vertex_sq_le p v _ _ i

/-- Dropping the first spectator at each step gives a bound independent
of the displacement, even if a pair coalesces. -/
theorem integral_bound {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    (hp : 0 < p) (hc : OrderedControl (p/2) ρ M) (v : Point 2) (n : ℕ) :
    (∫ z, product p v z ∂Measure.pi (fun _ : Fin (n+1) => ρ)) ≤
      ρ.real Set.univ * ∏ k ∈ Finset.range n, (2:ℝ)^p * (((k+2:ℕ):ℝ)+2) * M := by
  induction n with
  | zero => simp [product, integral_const, measureReal_def, Measure.pi_univ]
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin (n+1) => ρ)
    let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Point 2)
      (0 : Fin (n+1)).succ).symm
    have he : MeasurePreserving π (ρ.prod ν) (Measure.pi (fun _ => ρ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => ρ) (0 : Fin (n+1)).succ).symm
    let F := product p v ∘ π
    have hi : Integrable F (ρ.prod ν) :=
      (he.integrable_comp (product_measurable p v _).aestronglyMeasurable).mpr
        (product_integrable hp hc v (n+1))
    let C := (2:ℝ)^p * (((n+2:ℕ):ℝ)+2) * M
    have hb (z : Config 2 (n+1)) : (∫ u, F (u,z) ∂ρ) ≤ C * product p v z := by
      simp only [F, Function.comp_apply, π, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, product_insert, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (row_control hp hc v (z 0) (Fin.tail z)).2
        (product_nonneg _ _ _)
    rw [← he.integral_comp' (product p v)]
    change (∫ u, F u ∂ρ.prod ν) ≤ _
    rw [integral_prod_symm F hi]
    refine (integral_mono hi.integral_prod_right ((product_integrable hp hc v n).const_mul C)
      hb).trans ?_
    have hC : 0 ≤ C := mul_nonneg (by positivity) hc.nonneg
    rw [integral_const_mul, Finset.prod_range_succ, ← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right ih hC

/-- A compact set of centers and spectators has one common bound for
all choices of the offset `v`. -/
theorem uniform_bound (hp : 0 < p) (hp' : p < 3)
    {K : Set (Config 2 (n+1))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Point 2, (∫ z in K, product p v z) ≤ C := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  let L := Metric.closedBall (0 : Point 2) R
  have hL : volume L ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict L) :=
    isFiniteMeasure_restrict.mpr hL
  have hc := rowControl (Δ := p/2) (half_pos hp) (by linarith) hL one_pos
  have he : (volume : Measure (Config 2 (n+1))).restrict (Set.univ.pi fun _ => L) =
      Measure.pi (fun _ => volume.restrict L) :=
    Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure (Point 2))) (fun _ => L)
  have hsub : K ⊆ Set.univ.pi (fun _ : Fin (n+1) => L) := by
    intro z hz i _
    rw [show L = Metric.closedBall (0 : Point 2) R from rfl, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm z i).trans (hR z hz)
  let C := (volume.restrict L).real Set.univ *
    ∏ k ∈ Finset.range n, (2:ℝ)^p * (((k+2:ℕ):ℝ)+2) * rowCost (p/2) 1 L
  refine ⟨max 1 C, one_pos.trans_le (le_max_left _ _), fun v => ?_⟩
  have hi := product_integrable hp hc v n
  have hb := integral_bound hp hc v n
  rw [← he] at hi hb
  exact (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (ae_of_all _ (product_nonneg p v)) hi).trans (hb.trans (le_max_right _ _))

end TwoPointRow

variable {n : ℕ} {p : ℝ}

/-- Uniform local second moments in the range available from the strict
upper bound for the magnetic scaling dimension. -/
theorem twoVertex_sq_bound (hp : 0 < p) (hp' : p < 3/2)
    {K : Set (Config 2 (n+1))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Point 2,
      IntegrableOn (fun z => (∏ i, twoVertex p v (z 0) (Fin.tail z) i)^2) K ∧
      (∫ z in K, (∏ i, twoVertex p v (z 0) (Fin.tail z) i)^2) ≤ C := by
  have hu : 2*p < 3 := by linarith
  obtain ⟨C, hC, hb⟩ := TwoPointRow.uniform_bound (mul_pos two_pos hp) hu hK
  let d := ((n+3 : ℕ):ℝ)^n
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d*C, mul_pos hd hC, fun v => ?_⟩
  have hi : IntegrableOn (TwoPointRow.product (2*p) v) K :=
    (twoVertex_integrable (mul_pos two_pos hp) hu v n).integrableOn_isCompact hK
  have hs : IntegrableOn (fun z => TwoPointRow.product p v z ^ 2) K := by
    refine (hi.const_mul d).mono'
      ((TwoPointRow.product_measurable p v n).pow_const (2:ℕ)).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact TwoPointRow.product_sq_le p v z
  refine ⟨hs, (integral_mono hs (hi.const_mul d) (TwoPointRow.product_sq_le p v)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb v) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
