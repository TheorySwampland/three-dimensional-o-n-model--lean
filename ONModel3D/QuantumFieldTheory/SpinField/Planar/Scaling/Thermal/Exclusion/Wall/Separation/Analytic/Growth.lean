module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Insertion

/-! Each insertion adds one stress and increases the parameter
degree by at most two. At depth p the derivative thus costs at most
a fixed multiple of p + 1 in the packing norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory
open Delete.Exterior.Packing (History Admits Active sites rate sites_cons density_nonneg rate_pos)
open Delete.Exterior.Packing renaming Geometry → PackingGeometry, density → cost
open scoped Classical

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c B A δ R q r t : ℝ} {M p n : ℕ}
    {K : Coefficients E J} {F : Readout E J} {s : Slots E J} {d : Fin 3} {k : ℕ}

def bound (R q : ℝ) (n p : ℕ) := R * q^n * ((p+1).ascFactorial n : ℝ)

def Growth (c A R q r : ℝ) (n : ℕ) (F : Readout E J) : Prop :=
  ∀ p : ℕ, ∀ s, History c s → (sites s).card ≤ p → ∀ k, k ≤ 2*p →
    ∀ t ∈ Metric.ball (0:ℝ) r, ‖F s k t‖ ≤ cost A s * bound R q n p

theorem bound_nonneg (hR : 0 ≤ R) (hq : 0 ≤ q) (n p : ℕ) :
    0 ≤ bound R q n p := by unfold bound; positivity

theorem bound_succ (R q : ℝ) (n p : ℕ) :
    bound R q (n+1) p = (p+1 : ℝ) * q * bound R q n (p+1) := by
  unfold bound
  rw [Nat.ascFactorial_succ,← Nat.succ_ascFactorial,pow_succ]
  push_cast
  ring

omit [MeasurableSpace E] [Fintype J] in
theorem Growth.child (h : Growth c A R q r n F) (hc : 0 < c) (hs : History c s)
    (hp : (sites s).card ≤ p) (hk : k ≤ 2*p) (ht : t ∈ Metric.ball (0:ℝ) r) :
    ∀ y, Admits c (sites s) y → ∀ j,
      ‖F ((y,j)::s) (k+d.val) t‖ ≤ cost A ((y,j)::s) * bound R q n (p+1) := by
  intro y hy j
  refine h (p+1) ((y,j)::s) ⟨hs,hy⟩ ?_ (k+d.val) (by omega) _ ht
  rw [sites_cons,Finset.card_insert_of_notMem (hy.new hc)]
  exact Nat.succ_le_succ hp

theorem Growth.estimate (h : Growth c A R q r n F) (hg : PackingGeometry ν c B M)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (ha : ∀ s, History c s → ∀ d, Active ν c δ s (K s d))
    (hl : Layer ν c r K F) (hs : History c s) (hp : (sites s).card ≤ p)
    (hk : k ≤ 2*p) (ht : t ∈ Metric.ball (0:ℝ) r) (d : Fin 3) :
    Integrable (insertion K F s k d t) ν ∧
      ‖∫ y, insertion K F s k d t y ∂ν‖ ≤
        cost A s * (((sites s).card+1) * (δ*A*rate c B M) * bound R q n (p+1)) :=
  insertion_bound hg hs (ha s hs d) (hl.measured s hs k d t ht) hA hδ
    (bound_nonneg hR hq ..) (h.child hg.positive hs hp hk ht)

def ratio (c B A δ : ℝ) (M : ℕ) := 2 + 3 * (δ*A*rate c B M)

theorem ratio_pos (hg : PackingGeometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    0 < ratio c B A δ M := by
  have h := rate_pos hg.positive hg.bound M
  unfold ratio
  positivity

theorem Growth.step (h : Growth c A R (ratio c B A δ M) r n F)
    (hg : PackingGeometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : ∀ s, History c s → ∀ d, Active ν c δ s (K s d))
    (hl : Layer ν c r K F) :
    Growth c A R (ratio c B A δ M) r (n+1) (next F) := by
  intro p s hs hp k hk t ht
  have hq := (ratio_pos hg hA hδ).le
  have hc := density_nonneg hA s
  have hb := bound_nonneg hR hq n (p+1)
  have hv := (rate_pos hg.positive hg.bound M).le
  rw [next,(hl.step s hs k t ht).deriv,speed,bound_succ]
  have hf : ‖(k:ℝ) * F s (k-1) t‖ ≤
      k * (cost A s * bound R (ratio c B A δ M) n (p+1)) := by
    rw [norm_mul,Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (h (p+1) s hs (by omega) (k-1) (by omega) t ht)
      (Nat.cast_nonneg _)
  refine (norm_add_le ..).trans ((add_le_add hf ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun d _ => (h.estimate hg hA hδ hR hq ha hl hs hp hk ht d).2))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have he : (k:ℝ) ≤ 2 * (p+1 : ℝ) := by exact_mod_cast (show k ≤ 2*(p+1) by omega)
  have hi : ((sites s).card : ℝ) + 1 ≤ (p:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hp
  refine (add_le_add (mul_le_mul_of_nonneg_right he (mul_nonneg hc hb))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity)) hb) hc)
      (by norm_num : (0:ℝ) ≤ 3))).trans_eq ?_
  unfold ratio
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
