module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Series


/-! The marked rows have radius of convergence strictly larger
than one. Testing by a graph or a word preserves that property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


def fast (u : ℕ → E) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ, ∀ n : ℕ, ‖u n‖ * r^n ≤ C

def term (u : ℕ → E) (t : ℝ) (n : ℕ) := t^n • u n

theorem absolute {u : ℕ → E} {r C t : ℝ}
    (h : ∀ n, ‖u n‖ * r^n ≤ C) (ht : |t| < r) :
    Summable (fun i => ‖term u t i‖) := by
  have hr := (abs_nonneg _).trans_lt ht
  have hs := summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hr.le)
    ((div_lt_one hr).mpr ht)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => ?_) (hs.mul_right C)
  have h₁ := mul_le_mul_of_nonneg_left (h i) (pow_nonneg (div_nonneg (abs_nonneg t) hr.le) i)
  refine le_trans ?_ h₁
  rw [term,norm_smul,norm_pow,Real.norm_eq_abs,div_pow,mul_left_comm,div_mul_cancel₀ _
    (pow_ne_zero _ hr.ne'),mul_comm]

variable {u : ℕ → E}

theorem fast.analytic [CompleteSpace E] (h : fast u) :
    AnalyticOnNhd ℝ (series u) (Set.Icc 0 1) := by
  obtain ⟨r,hr,C,hC⟩ := h
  intro t ht
  exact Radial.analytic (r := ⟨r,zero_le_one.trans hr.le⟩) hC
    ((abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hr))

theorem fast.absolute (h : fast u) {t : ℝ} (ht : |t| ≤ 1) :
    Summable (fun i => ‖term u t i‖) := by
  obtain ⟨_,hr,_,hC⟩ := h
  exact Radial.absolute hC (ht.trans_lt hr)

omit [NormedSpace ℝ E] in
theorem fast.bound (h : fast u) : ∃ C, ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨r,hr,C,hC⟩ := h
  exact ⟨C,fun n => (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans (hC n)⟩

theorem fast.map {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : fast u)
    (L : E →L[ℝ] X) : fast (fun n => L (u n)) := by
  obtain ⟨r,hr,C,hC⟩ := h
  refine ⟨r,hr,‖L‖*C,fun n => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (L.le_opNorm _)
    (pow_nonneg (zero_le_one.trans hr.le) n)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

theorem fast.test [CompleteSpace E] (h : fast u) (L : E →L[ℝ] ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    L (series u t) = series (fun n => L (u n)) t := by
  have hs := L.hasSum (h.absolute ht).of_norm.hasSum
  simpa only [series,term,map_smul] using hs.tsum_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
