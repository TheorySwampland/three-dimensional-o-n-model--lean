module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the variation of a signed polynomial from a common relative
estimate and one second moment of the original coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open WordJet
open scoped Classical

/-- The whole polynomial is integrated only in the original law.
The rare part of the stationary law pays for its probability itself. -/
theorem variation_of_good (P : Pair) (Z : P.Ω → ℝ) {g : Finset P.Ω}
    {δ ε K : ℝ} (hg : g ⊆ P.atoms) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hk : 0 ≤ K)
    (hm : ∑ x ∈ P.atoms, P.q x ≤ 1)
    (he : ∑ x ∈ P.atoms \ g, (P.p x + P.q x) ≤ ε^2)
    (hz : ∀ x ∈ g, 0 < P.q x ∧ |P.p x / P.q x - Z x| ≤ δ)
    (h₂ : ∑ x ∈ P.atoms, P.q x * Z x ^ 2 ≤ K ^ 2) :
    variation P.atoms P.p (fun x => P.q x * Z x) ≤ δ + ε^2 + ε*K := by
  have hp (x) (hx : x ∈ P.atoms \ g) := P.left x (mem_sdiff.mp hx).1
  have hq (x) (hx : x ∈ P.atoms \ g) := P.right x (mem_sdiff.mp hx).1
  have hpb := sum_nonneg hp
  have hqb := sum_nonneg hq
  rw [sum_add_distrib] at he
  have hgood : (∑ x ∈ g, |P.p x - P.q x * Z x|) ≤ δ := by
    calc
      _ ≤ ∑ x ∈ g, P.q x * δ := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hq', hu⟩ := hz x hx
        have hh := mul_le_mul_of_nonneg_left hu hq'.le
        have hi : |P.p x - P.q x * Z x| = P.q x * |P.p x / P.q x - Z x| := by
          calc
            _ = |P.q x * (P.p x / P.q x - Z x)| := by
              rw [mul_sub, mul_div_cancel₀ _ hq'.ne']
            _ = _ := by rw [abs_mul, abs_of_pos hq']
        exact hi.le.trans hh
      _ ≤ δ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left hδ
          ((sum_le_sum_of_subset_of_nonneg hg fun x hx _ => P.right x hx).trans hm)

  have hbad : (∑ x ∈ P.atoms \ g, P.q x * |Z x|) ≤ ε*K := by
    apply first_moment hk hε hq
    · linarith only [he, hpb]
    · simp only [sq_abs]
      exact restrict_square sdiff_subset P.right h₂
  have hrest : (∑ x ∈ P.atoms \ g, |P.p x - P.q x * Z x|) ≤ ε^2 + ε*K := by
    have hle (x) (hx : x ∈ P.atoms \ g) :
        |P.p x - P.q x * Z x| ≤ P.p x + P.q x * |Z x| := by
      simpa only [abs_mul, abs_of_nonneg (hp x hx), abs_of_nonneg (hq x hx)] using
        abs_sub (P.p x) (P.q x * Z x)
    apply (sum_le_sum hle).trans
    rw [sum_add_distrib]
    exact add_le_add (by linarith only [he, hqb]) hbad
  unfold variation
  rw [← sum_sdiff hg]
  exact (add_le_add hrest hgood).trans_eq (by ring)

/-- Paying two extra powers before discarding bad paths absorbs one
inverse power in the second-moment estimate. -/
theorem variation_power (P : Pair) (Z : P.Ω → ℝ) {g : Finset P.Ω}
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/4) (R : ℕ)
    (hg : g ⊆ P.atoms) (hm : ∑ x ∈ P.atoms, P.q x ≤ 1)
    (he : ∑ x ∈ P.atoms \ g, (P.p x + P.q x) ≤ a ^ (2*(R+2)))
    (hz : ∀ x ∈ g, 0 < P.q x ∧ |P.p x / P.q x - Z x| ≤ a ^ (R+1))
    (h₂ : ∑ x ∈ P.atoms, P.q x * Z x ^ 2 ≤ (a⁻¹)^2) :
    variation P.atoms P.p (fun x => P.q x * Z x) ≤ a ^ R := by
  rw [mul_comm 2, pow_mul] at he
  apply (variation_of_good P Z hg (pow_nonneg ha.le _)
    (pow_nonneg ha.le _) (inv_nonneg.mpr ha.le) hm he hz h₂).trans
  have ha' : a ≤ 1 := by linarith only [hu]
  rw [← pow_mul, pow_succ _ (R+1), mul_inv_cancel_right₀ ha.ne']
  have h := pow_le_pow_of_le_one ha.le ha' (show R+1 ≤ (R+2)*2 by omega)
  simp only [pow_succ a R] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le R), pow_nonneg ha.le R]

/-- Common randomization or taking a marginal never increases the
variation error. This applies to signed coefficients before clipping. -/
theorem postprocess {Ω Y : Type*} (S : Finset Ω) (T : Finset Y) (K : Ω → Y → ℝ)
    (p q : Ω → ℝ) (hp : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ K x y)
    (hm : ∀ x ∈ S, ∑ y ∈ T, K x y ≤ 1) :
    variation T (fun y => ∑ x ∈ S, p x * K x y) (fun y => ∑ x ∈ S, q x * K x y) ≤
      variation S p q := by
  unfold variation
  simp only [← sum_sub_distrib, ← sub_mul]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  have hxy (y : Y) (hy : y ∈ T) :
      |(p x - q x) * K x y| = |p x - q x| * K x y := by
    rw [abs_mul, abs_of_nonneg (hp x hx y hy)]
  rw [sum_congr rfl hxy, ← mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) (hm x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
