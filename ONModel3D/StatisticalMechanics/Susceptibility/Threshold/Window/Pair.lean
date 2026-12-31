module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Word
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Mixed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Product

/-! Real dipoles with signed weights on a finite set. A common envelope
for the coefficients reduces every even moment to the all-ones magnetic
moment, also for a finite free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open PhaseDiagram Synchronous Response.Window Response.Field
open scoped ComplexConjugate

def sumPair (s : Finset Site) (w : Site × Site → ℝ) : Reading :=
  ∑ z ∈ s ×ˢ s, w z • dipole z

private theorem all_ones (d R : ℕ) (σ : SpinConfiguration 2) :
    sumPair (box (side d R)) (fun _ => 1) σ =
      Complex.normSq (phase (d := d) (R := R) (fun _ => 1) σ) := by
  conv_rhs => rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  simp only [phase, one_mul, map_sum, Finset.sum_mul_sum, Complex.re_sum, sumPair,
    ContinuousMap.sum_apply, one_smul, Finset.sum_product, ← Finset.sum_coe_sort (box (side d R))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (((XY.point (σ a.val) / XY.point (σ b.val) : Circle) : ℂ)).re = _
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem sum_one_pow (d R m : ℕ) :
    (sumPair (box (side d R)) (fun _ => 1)) ^ m = plain d R m := by
  have he : plain d R m = word (d := d) (R := R) (fun _ => 1) m m := by
    ext σ
    simp only [plain, charge, word, ContinuousMap.sum_apply, atom_apply, coef,
      Finset.prod_const_one, map_one, one_mul, cosine_apply, XY.re]
  ext σ
  rw [he, ContinuousMap.pow_apply, word_apply, all_ones, Complex.mul_conj,
    Complex.ofReal_re, map_pow]

private def edge (z : Site × Site) := XY.evaluation z.1 / XY.evaluation z.2

private theorem expand (μ : Law) (q : XY.Charge Site) (s : Finset Site)
    (w : Site × Site → ℝ) (X : Reading) :
    E μ (cosine q * (sumPair s w * X)) =
      ∑ z ∈ s ×ˢ s, w z * ((1/2:ℝ) * (E μ (cosine (q * edge z) * X) +
        E μ (cosine (q / edge z) * X))) := by
  rw [← mul_assoc, sumPair, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_smul_comm, dipole, cosine_mul, smul_mul_assoc, smul_mul_assoc,
    add_mul, map_smul, map_smul, map_add, smul_eq_mul, smul_eq_mul]
  rfl

variable {μ : Law} {β A : ℝ} {Λ s : Finset Site} {w : Site × Site → ℝ}

private theorem compare_charge (hβ : 0 ≤ β)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) (hs : s ⊆ Λ)
    (hw : ∀ z ∈ s ×ˢ s, |w z| ≤ A) (m : ℕ) (q : XY.Charge Site) (hq : Wick.Inside Λ q) :
    |E μ (cosine q * (sumPair s w)^m)| ≤
      A^m * E (XY.freeState β) (cosine q * (sumPair s (fun _ => 1))^m) := by
  induction m generalizing q with
  | zero =>
    simp only [pow_zero, mul_one, one_mul]
    obtain ⟨hn, hl⟩ := hq.comparison hβ hμ
    exact (abs_of_nonneg (show 0 ≤ E μ (cosine q) from hn)).le.trans hl
  | succ m ih =>
    rw [pow_succ', pow_succ' (sumPair _ _), expand, expand, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    have h : Wick.Inside Λ (edge z) :=
      (Wick.inside_site (hs hx)).div (Wick.inside_site (hs hy))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), one_mul]
    refine (mul_le_mul (hw z hz) (mul_le_mul_of_nonneg_left
      ((abs_add_le ..).trans (add_le_add (ih _ (hq.mul h)) (ih _ (hq.div h))))
      (by norm_num : (0:ℝ) ≤ 1/2)) (by positivity) ((abs_nonneg _).trans (hw z hz))).trans_eq ?_
    ring

theorem compare (hβ : 0 ≤ β)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) (hs : s ⊆ Λ)
    (hw : ∀ z ∈ s ×ˢ s, |w z| ≤ A) (m : ℕ) :
    |E μ ((sumPair s w)^m)| ≤ A^m * E (XY.freeState β) ((sumPair s (fun _ => 1))^m) := by
  have he : cosine 1 = 1 := by
    ext σ
    change XY.re (1:Circle) = 1
    simp [XY.re]
  simpa only [he, one_mul] using compare_charge hβ hμ hs hw m 1 (Wick.inside_one Λ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
end
