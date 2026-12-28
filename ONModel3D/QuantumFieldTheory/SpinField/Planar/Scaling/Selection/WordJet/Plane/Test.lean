module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed tests for a change of base with a remaining test variable.
At each fixed degree the sign can be chosen on the whole local record.
This avoids a cost depending on the number of atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset Filter PowerSeries Thread Real
open Meet.Sparse

variable {P : Meet.Pair} {M : Marginal P} {u : Thread.Local M}
    {a δ : ℝ} {k m : ℕ}

def Tested (u : Thread.Local M) (k m : ℕ) (δ : ℝ) : Prop :=
  ∀ h ≤ k, ∀ φ : M.data.Ω → ℝ, (∀ x ∈ M.data.atoms, |φ x| ≤ 1) →
    |(∑ x ∈ M.data.atoms, M.data.p x * coeff h (u.target x) * φ x) -
      ∑ x ∈ M.data.atoms, M.data.q x * coeff h (read m (u.source x)) * φ x| ≤ δ

theorem Tested.coefficient (ht : Tested u k m δ) {h : ℕ} (hh : h ≤ k) :
    ∑ x ∈ M.data.atoms, |coeff h (C (M.data.p x) * u.target x -
      C (M.data.q x) * read m (u.source x))| ≤ δ := by
  let Z (x : M.data.Ω) :=
    M.data.p x * coeff h (u.target x) - M.data.q x * coeff h (read m (u.source x))
  let φ (x : M.data.Ω) : ℝ := if 0 ≤ Z x then 1 else -1
  have he := ht h hh φ (fun _ _ => by unfold φ; split <;> simp)
  rw [← sum_sub_distrib] at he
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans he)
  refine sum_congr rfl fun x _ => ?_
  rw [map_sub, coeff_C_mul, coeff_C_mul, ← sub_mul]
  change |Z x| = Z x * φ x
  unfold φ
  split
  · next h => rw [abs_of_nonneg h, mul_one]
  · next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]

theorem Tested.variation (ht : Tested u k m δ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    u.variation k m a ≤ (k+1:ℝ) * δ := by
  simp only [Thread.Local.variation, Thread.Local.discrepancy, testNorm, radius_eq,
    realNorm_eq, abs_of_nonneg ha]
  rw [sum_comm]
  refine le_trans ?_ (le_of_eq (show (∑ _ ∈ range (k+1), δ) = _ by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun j hj => le_trans ?_ (ht.coefficient (mem_range_succ_iff.mp hj))
  exact sum_le_sum fun _ _ => mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ha hu)

variable {ι J K : Type*} {l : Filter ι} {scl : ι → ℝ} {H : ι → History}
    {v : ∀ s, Thread.Path (H s)} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- The spatial order and seminorm may depend on the source cutoff. -/
structure Tests (l : Filter ι) (scl : ι → ℝ) (H : ι → History)
    (v : ∀ s, Thread.Path (H s)) (k : ℕ) (d : ℕ → J → ι → ℝ) (r : ℕ → K → ι → ℝ) : Prop where
  solve : ∀ᶠ m in atTop, Meet.Interior l scl m (d m) (r m)
  check : ∀ᶠ m in atTop, ∃ (j : J) (b : ℕ), ∀ᶠ s in l, ∀ i < (H s).length,
    Tested ((v s).joint i) k m (Meet.window scl s ^ b * ‖d m j s‖) ∧
    Tested ((v s).prior i) k m (Meet.window scl s ^ b * ‖d m j s‖)

theorem Tests.bound (h : Tests l scl H v k d r) (ha : Meet.PositiveScale l scl) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ i < (H s).length,
      ((v s).joint i).variation k m (scl s) + ((v s).prior i).variation k m (scl s) ≤ scl s^A := by
  filter_upwards [h.solve, h.check, eventually_ge_atTop (A+1)] with m hm hr hm'
  obtain ⟨j, b, hj⟩ := hr
  obtain ⟨C, hC, he⟩ := (hm.bound ha j).exists_pos
  let D := 2*(k+1:ℝ)*C
  have hd : 0 < D := by unfold D; positivity
  have hh := Thread.log_power ha b zero_lt_one (inv_pos.mpr hd)
  filter_upwards [ha.pos, ha.large, ha.zero.eventually_le_const zero_lt_one, hj, he.bound, hh]
    with s hs hw hu ht htest hc i hi
  obtain ⟨hx,hy⟩ := ht i hi
  refine (add_le_add (hx.variation hs.le hu) (hy.variation hs.le hu)).trans ?_
  rw [rpow_one] at hc
  rw [Real.norm_of_nonneg (pow_nonneg hs.le m)] at htest
  have hv := htest.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le hu hm') hC.le)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (pow_nonneg (zero_le_one.trans hw) _))
    (by positivity)) (by norm_num)).trans ?_
  calc
    _ = D * (Meet.window scl s ^ b * scl s) * scl s^A := by unfold D; rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hs.le _)
      ((mul_le_mul_of_nonneg_left hc hd.le).trans_eq (mul_inv_cancel₀ hd.ne'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
