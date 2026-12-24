module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Bulk
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Power
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The pairing of two macroscopic sources is insensitive to single spins. The
sources are split into their positive and negative parts, and the total mean
change and the moments of the pairing bound the change of every order,
continuity/sensitivity.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Source)
open Mark (Axes)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Finset Site} {f g : Site → ℝ} {L R : ℕ} {q B : ℝ}

/-- The change of a reading as an integral over a product. -/
theorem change_eq {Ψ : SpinConfiguration N → ℝ} (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B)
    (hq : 0 ≤ q) (x : Site) :
    Integrable (fun p : Spin N × SpinConfiguration N => |Ψ (update p.2 x p.1) - Ψ p.2| ^ q)
      ((sphereLaw N).prod ν.toMeasure) ∧ change ν q Ψ x =
        ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ^ q ∂(sphereLaw N).prod ν.toMeasure := by
  have hi : Integrable (fun p : Spin N × SpinConfiguration N => |Ψ (update p.2 x p.1) - Ψ p.2| ^ q)
      ((sphereLaw N).prod ν.toMeasure) :=
    Integrable.of_bound ((measurable_replace hΨ x).pow_const q).aestronglyMeasurable ((2 * B) ^ q)
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_change_le hB p) hq)
  exact ⟨hi, (integral_prod_symm _ hi).symm⟩

theorem change_nonneg (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℝ)
    (Ψ : SpinConfiguration N → ℝ) (x : Site) : 0 ≤ change ν q Ψ x :=
  integral_nonneg fun _ => integral_nonneg fun _ => by positivity

/-- The change of a finite combination with coefficients bounded by one. -/
theorem change_sum_le {ι : Type*} (s : Finset ι) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1)
    {Φ : ι → SpinConfiguration N → ℝ} (hm : ∀ i, Measurable (Φ i)) (hB : ∀ i σ, |Φ i σ| ≤ B)
    (hq : 1 ≤ q) (x : Site) : change ν q (fun σ => ∑ i ∈ s, c i * Φ i σ) x ≤
      (s.card : ℝ) ^ (q - 1) * ∑ i ∈ s, change ν q (Φ i) x := by
  have hq0 : 0 ≤ q := by linarith
  have hS : Measurable fun σ => ∑ i ∈ s, c i * Φ i σ :=
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hSB (σ) : |∑ i ∈ s, c i * Φ i σ| ≤ ∑ _i ∈ s, B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (hB i σ))
  have h1 := change_eq (ν := ν) hS hSB hq0 x
  have h2 (i : ι) := change_eq (ν := ν) (hm i) (hB i) hq0 x
  rw [h1.2, Finset.sum_congr rfl fun i _ => (h2 i).2, ← integral_finsetSum _ fun i _ => (h2 i).1,
    ← integral_const_mul]
  refine integral_mono h1.1 ((integrable_finsetSum _ fun i _ => (h2 i).1).const_mul _) fun p => ?_
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hq0)
    (Real.rpow_sum_le_const_mul_sum_rpow s
      (fun i => Φ i (update p.2 x p.1) - Φ i p.2) hq)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i)

/-- The part of a source of one sign. -/
def part (b : Bool) (f : Site → ℝ) (x : Site) : ℝ := max (sign b * f x) 0

theorem part_nonneg (b : Bool) (f : Site → ℝ) (x : Site) : 0 ≤ part b f x := le_max_right _ _

theorem sum_part (f : Site → ℝ) (x : Site) : ∑ b : Bool, sign b * part b f x = f x := by
  rcases le_total 0 (f x) with h | h <;> simp [part, sign, h]

theorem source_part (hf : Source L R P f) (b : Bool) : Source L R P (part b f) :=
  ⟨hf.inside, fun x => by
    rw [abs_of_nonneg (part_nonneg b f x)]
    refine max_le ((le_abs_self _).trans ?_) zero_le_one
    rw [abs_mul, Frozen.sign_abs, one_mul]
    exact hf.bound x⟩

/-- The pairing as a combination of pairings of nonnegative sources. -/
theorem pairing_parts (β : ℝ) (E : Axes N) (R : ℕ) (P Q : Finset Site) (f g : Site → ℝ) :
    pairing β E R P Q f g = fun σ => ∑ b : Bool × Bool,
      sign b.1 * sign b.2 * pairing β E R P Q (part b.1 f) (part b.2 g) σ := by
  funext σ
  have h (x y : Site) (k : ℝ) : f x * g y * k =
      ∑ b : Bool × Bool, sign b.1 * sign b.2 * (part b.1 f x * part b.2 g y * k) := by
    rw [← sum_part f x, ← sum_part g y, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [pairing, h]
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  refine congrArg (· / _) ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

/-- The unit axis orthogonal to the magnetization. -/
theorem exists_transverse (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ e f : Spin N, Frozen.IsSelectedState β e 0 ν ∧ 0 < ⟪e.val, (Local.axisP E).val⟫_ℝ ∧
      ⟪e.val, f.val⟫_ℝ = 0 := by
  obtain ⟨e, hs, hp, heq, -⟩ := exists_aligned hβ hν ha
  have h0 : E.q - E.p ≠ 0 := fun h => by
    have h1 := E.orthogonal
    rw [sub_eq_zero.mp h, real_inner_self_eq_norm_sq, E.norm_p] at h1
    norm_num at h1
  refine ⟨e, ⟨‖E.q - E.p‖⁻¹ • (E.q - E.p), ?_⟩, hs, hp, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · rw [real_inner_smul_right, inner_sub_right, heq, sub_self, mul_zero]

/-- A real moment from an integer one. -/
theorem integral_rpow_le {Ψ : SpinConfiguration N → ℝ} (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B)
    {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : r ≤ m) : ∫ σ, |Ψ σ| ^ r ∂ν.toMeasure ≤
      1 + ∫ σ, |Ψ σ| ^ m ∂ν.toMeasure := by
  have h1 : Integrable (fun σ => |Ψ σ| ^ r) ν.toMeasure :=
    Integrable.of_bound (hΨ.abs.pow_const r).aestronglyMeasurable (B ^ r) (.of_forall fun σ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hB σ) hr)
  have h2 : Integrable (fun σ => |Ψ σ| ^ m) ν.toMeasure :=
    Integrable.of_bound (hΨ.abs.pow_const m).aestronglyMeasurable (B ^ m) (.of_forall fun σ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) m)
  refine (integral_mono h1 ((integrable_const 1).add h2) fun σ => ?_).trans_eq ?_
  · simp only [Pi.add_apply]
    have h0 : 0 ≤ |Ψ σ| := abs_nonneg _
    rcases le_total |Ψ σ| 1 with h | h
    · exact (Real.rpow_le_one h0 h hr).trans (le_add_of_nonneg_right (by positivity))
    · rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le h hm).trans (le_add_of_nonneg_left zero_le_one)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const 1) h2, integral_const, probReal_univ, one_smul]

theorem abs_pairing_le_card (hβ : 0 < β) (hf : Source L R P f) (hg : Source L R Q g) (hR : 1 ≤ R)
    (σ : SpinConfiguration N) : |pairing β E R P Q f g σ| ≤ P.card * Q.card := by
  have hR0 : (1:ℝ) ≤ (R:ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hR)
  have h := abs_couple_le hβ.le (Local.axisP E) P Q f g σ
  have h1 : ∑ x ∈ P, ∑ y ∈ Q, |f x * g y| ≤ P.card * Q.card := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_).trans_eq
      (b := ∑ _x ∈ P, ∑ _y ∈ Q, (1:ℝ)) (by simp)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound x)).trans (hg.bound y)
  change |couple β (Local.axisP E) P Q f g σ / (R:ℝ) ^ 5| ≤ _
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hR0)]
  exact (div_le_self (abs_nonneg _) hR0).trans (h.trans h1)

/-- The total change of the pairing of two nonnegative sources, of every order. -/
theorem exists_change_nonneg (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (L M : ℕ)
    (hq : 1 ≤ q) : ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ P Q f g, Source L R P f → Source L R Q g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        ∑ x ∈ box (M * R), change ν q (pairing β E R P Q f g) x ≤ C * (R:ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨e, u, hs, hp, hu⟩ := exists_transverse hβ hν ha
  let m := ⌈2 * q - 1⌉₊
  have hm : 2 * q - 1 ≤ m := Nat.le_ceil _
  have hm1 : 1 ≤ m := by
    have h : (1:ℝ) ≤ m := by linarith
    exact_mod_cast h
  obtain ⟨V, hV0, hV⟩ := exists_pairing_moment hβ hν ha L (m := 2) (by norm_num)
  obtain ⟨W, hW0, hW⟩ := exists_pairing_moment hβ hν ha L hm1
  let K := 4 * (9750 ^ 2 * Real.exp (12 * |β|) ^ 2 * (2 * (M:ℝ) + 1) ^ 2 * (2 * L + 1) ^ 5) +
    2 * √(12 * V * (2 * M + 1) ^ 3)
  let A := Real.exp (12 * |β|) * √(2 ^ (2 * q) * (1 + W))
  refine ⟨A * √((2 * M + 1) ^ 3 * K), fun R hR P Q f g hf hg h0 h0' => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let Ψ := pairing β E R P Q f g
  have hΨ : Measurable Ψ := measurable_pairing hβ R P Q f g
  have hB := abs_pairing_le_card (E := E) hβ hf hg hR
  have h1 : ∑ x ∈ box (M * R), shiftMean β x ν Ψ ≤ K * (R:ℝ) ^ 2 :=
    sum_couple_change_le (P := P) (Q := Q) hβ hν hs E.two_le hp.le hu hf hg h0 h0' hR M
      ((integral_congr_ae (.of_forall fun σ => (sq_abs _).symm)).trans_le (hV R hR P Q f g hf hg))
  have h2 : ∫ σ, |Ψ σ| ^ (2 * q - 1) ∂ν.toMeasure ≤ 1 + W :=
    (integral_rpow_le hΨ hB (by linarith) hm).trans
      (add_le_add_right (hW R hR P Q f g hf hg) 1)
  refine (sum_change_le hν.gibbs (box (M * R)) hΨ hB hq h2).trans ?_
  have hK : 0 ≤ K := by positivity
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have h3 : (R:ℝ) ^ (5 / 2 : ℝ) = √((R:ℝ) ^ 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  rw [h3, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ (2 * M + 1) ^ 3 * (R:ℝ) ^ 3 * (K * (R:ℝ) ^ 2) :=
        mul_le_mul (card_box_le hR M) h1 (Finset.sum_nonneg fun x _ =>
          integral_nonneg fun _ => abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- continuity/sensitivity.md: the average change of the pairing in one spin is
at most a negative power of the scale, uniformly in the sources. -/
theorem sensitivity (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : Sensitivity β E ν := by
  intro L M q hq
  obtain ⟨C, hC⟩ := exists_change_nonneg hβ hν ha L M hq
  refine ⟨1 / 2, by norm_num, 4 ^ (q - 1) * (4 * C), fun R hR P Q f g hf hg => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let Φ (b : Bool × Bool) := pairing β E R P Q (part b.1 f) (part b.2 g)
  have hc (b : Bool × Bool) : |sign b.1 * sign b.2| ≤ 1 := by
    rw [abs_mul, Frozen.sign_abs, Frozen.sign_abs, one_mul]
  have h1 (x : Site) : change ν q (pairing β E R P Q f g) x ≤
      4 ^ (q - 1) * ∑ b : Bool × Bool, change ν q (Φ b) x := by
    rw [pairing_parts]
    have h := change_sum_le (ν := ν) Finset.univ hc
      (fun b : Bool × Bool => measurable_pairing (E := E) hβ R P Q (part b.1 f) (part b.2 g))
      (fun b => abs_pairing_le_card (E := E) hβ (source_part hf b.1) (source_part hg b.2) hR) hq x
    simpa using h
  have h2 : ∑ x ∈ box (M * R), change ν q (pairing β E R P Q f g) x ≤
      4 ^ (q - 1) * (4 * (C * (R:ℝ) ^ (5 / 2 : ℝ))) := by
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun b _ => hC R hR P Q _ _ (source_part hf b.1) (source_part hg b.2)
      (part_nonneg _ _) (part_nonneg _ _)).trans_eq ?_
    simp
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans_eq ?_
  have h3 : (R:ℝ) ^ (5 / 2 : ℝ) = (R:ℝ) ^ (-(1 / 2) : ℝ) * (R:ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR0]
    norm_num
  rw [h3]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
