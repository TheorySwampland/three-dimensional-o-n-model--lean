module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An interior estimate on all bounded tests of one local box gives
total variation without a multiplicative cost for the number of atoms.
The support cost may depend polynomially on the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open Asymptotics Filter Finset PowerSeries Real
open Meet.Sparse

/-- Each side tests the same finite function of the local record. -/
def Checks (P : Meet.Pair) (f : P.Ω → Direction) (a : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ φ : P.Ω → ℝ, (∀ x ∈ P.atoms, |φ x| ≤ 1) →
    |(∑ x ∈ P.atoms, P.p x * φ x) -
      ∑ x ∈ P.atoms, P.q x * evaluate a m (f x) * φ x| ≤ δ

theorem Checks.variation {P : Meet.Pair} {f : P.Ω → Direction} {a δ : ℝ} {m : ℕ}
    (h : Checks P f a m δ) :
    Meet.Sparse.variation P.atoms P.p (fun x => P.q x * evaluate a m (f x)) ≤ δ := by
  let E (x : P.Ω) := P.p x - P.q x * evaluate a m (f x)
  let φ (x : P.Ω) : ℝ := if 0 ≤ E x then 1 else -1
  have hb (x) (_ : x ∈ P.atoms) : |φ x| ≤ 1 := by unfold φ; split <;> simp
  have ht := h φ hb
  rw [← sum_sub_distrib] at ht
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans ht)
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_mul]
  change |E x| = E x * φ x
  unfold φ
  split
  · next hx => rw [abs_of_nonneg hx, mul_one]
  · next hx => rw [abs_of_neg (lt_of_not_ge hx), mul_neg_one]

theorem local_variation {P : Meet.Pair} {M : Marginal P} {f : M.data.Ω → Direction}
    {a δ : ℝ} {m : ℕ} (h : Checks M.data f a m δ) (k : ℕ) :
    (Thread.Local.mk (M := M) (fun x => embed a (f x)) (fun _ => 1)).variation k m a ≤ δ := by
  refine le_trans (le_of_eq ?_) h.variation
  unfold Thread.Local.variation Meet.Sparse.variation
  refine sum_congr rfl fun x _ => ?_
  simp only [Thread.Local.discrepancy, read_embed, mul_one, ← map_mul, ← map_sub,
    testNorm, radius_C, realNorm_eq]

variable {ι J K : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Axis (H s)} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- The same interior comparison on each local joint record and its
prior. The order of the spatial seminorm is allowed to depend on m. -/
structure Tests (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (v : ∀ s, Axis (H s)) (d : ℕ → J → ι → ℝ) (r : ℕ → K → ι → ℝ) : Prop where
  solve : ∀ᶠ m in atTop, Meet.Interior l a m (d m) (r m)
  read : ∀ᶠ m in atTop, ∃ (j : J) (b : ℕ), ∀ᶠ s in l, ∀ i < (H s).length,
    Checks ((H s).step i).joint.data ((v s).added i) (a s) m (Meet.window a s ^ b * ‖d m j s‖) ∧
    Checks ((H s).step i).prior.data ((v s).near i) (a s) m (Meet.window a s ^ b * ‖d m j s‖)

theorem Tests.bound (h : Tests l a H v d r) (ha : Meet.PositiveScale l a) (k A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ i < (H s).length,
      (((v s).path (a s)).joint i).variation k m (a s) +
        (((v s).path (a s)).prior i).variation k m (a s) ≤ a s^A := by
  filter_upwards [h.solve, h.read, eventually_ge_atTop (A+1)] with m hm hr hm'
  obtain ⟨j, b, hj⟩ := hr
  obtain ⟨C, hC, he⟩ := (hm.bound ha j).exists_pos
  have hu := Thread.log_power ha b zero_lt_one (by positivity : 0 < (2*C)⁻¹)
  filter_upwards [ha.pos, ha.large, ha.zero.eventually_le_const zero_lt_one, hj, he.bound, hu]
    with s hs hw h₁ ht hd hc i hi
  obtain ⟨hx, hy⟩ := ht i hi
  refine (add_le_add (local_variation (M := ((H s).step i).joint) hx k)
    (local_variation (M := ((H s).step i).prior) hy k)).trans ?_
  rw [rpow_one] at hc
  rw [Real.norm_of_nonneg (pow_nonneg hs.le m)] at hd
  have hw' := zero_le_one.trans hw
  have hv := hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le h₁ hm') hC.le)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (pow_nonneg hw' _)) (by norm_num)).trans ?_
  calc
    _ = (2*C) * (Meet.window a s ^ b * a s) * a s^A := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hs.le _)
      ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed
