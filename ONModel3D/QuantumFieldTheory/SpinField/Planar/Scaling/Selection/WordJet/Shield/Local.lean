module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An estimate on local functionals in the conjugate exponent gives
the single-row coefficient moments used by the path. Only the two local
marginals of each step are tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open PowerSeries Finset Filter
open Meet.Sparse
open scoped Classical

variable {P : Meet.Pair} {D : P.Ω → Direction} {k p : ℕ} {K : ℝ}

/-- Dual estimate in exponent (p+2)/(p+1), raised to the power p+2. -/
def Probe (P : Meet.Pair) (D : P.Ω → Direction) (k p : ℕ) (K : ℝ) : Prop :=
  ∀ φ : P.Ω → ℝ, |∑ x ∈ P.atoms, P.q x * coeff k (D x) * φ x|^(p+2) ≤
    K * (∑ x ∈ P.atoms, P.q x * |φ x|^((p+2:ℝ)/(p+1)))^(p+1)

theorem Probe.moment (h : Probe P D k p K) (hK : 0 ≤ K) :
    ∑ x ∈ P.atoms, P.q x * |coeff k (D x)|^(p+2) ≤ K := by
  let d x := coeff k (D x)
  let φ x := d x * |d x|^p
  let M := ∑ x ∈ P.atoms, P.q x * |d x|^(p+2)
  have hm : 0 ≤ M := sum_nonneg fun x hx => mul_nonneg (P.right _ hx) (by positivity)
  have he (x : P.Ω) : |φ x|^((p+2:ℝ)/(p+1)) = |d x|^(p+2) := by
    rw [show |φ x| = |d x|^(p+1) by rw [pow_succ', show φ x = d x * |d x|^p from rfl,
      abs_mul, abs_pow, abs_abs],
      ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity : (p+1:ℝ) ≠ 0),
      show (p+2:ℝ) = ((p+2:ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
  have ht (x : P.Ω) : P.q x * coeff k (D x) * φ x = P.q x * |d x|^(p+2) := by
    rw [pow_add, sq_abs]
    change P.q x * d x * (d x * |d x|^p) = _
    ring
  have hu := h φ
  simp only [ht, he] at hu
  change |M|^(p+2) ≤ K * M^(p+1) at hu
  rw [abs_of_nonneg hm, pow_succ' M (p+1)] at hu
  rcases hm.eq_or_lt with hz | hz
  · exact hz.ge.trans hK
  exact le_of_mul_le_mul_right hu (pow_pos hz _)

variable {M : Marginal P} {F : M.data.Ω → Direction}

/-- Identification of the local law on the actual side. -/
structure Local (M : Marginal P) (F : M.data.Ω → Direction) : Prop where
  normalized : ∀ x ∈ M.data.atoms, coeff 0 (F x) = 1
  law : ∀ y ∈ M.data.atoms, ∑ x ∈ P.atoms with M.read x = y, P.q x = M.data.q y

theorem Local.transfer (h : Local M F) (G : M.data.Ω → ℝ) :
    ∑ x ∈ P.atoms, P.q x * G (M.read x) = ∑ y ∈ M.data.atoms, M.data.q y * G y := by
  rw [← sum_fiberwise_of_maps_to M.maps]
  refine sum_congr rfl fun y hy => ?_
  rw [← h.law y hy, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem Local.moment (h : Local M F) (hm : ∑ x ∈ P.atoms, P.q x ≤ 1) (hK : 1 ≤ K)
    (ht : Probe M.data F k (p-2) K) :
    ∑ x ∈ P.atoms, P.q x * |coeff k (F (M.read x))|^p ≤ K := by
  have hu := ht.moment (zero_le_one.trans hK)
  cases p with
  | zero => simpa only [pow_zero, mul_one] using hm.trans hK
  | succ p =>
    cases p with
    | zero =>
      have h₂ : ∑ x ∈ P.atoms, P.q x * |coeff k (F (M.read x))|^2 ≤ K := by
        rw [h.transfer (fun y => |coeff k (F y)|^2)]
        exact hu
      change ∑ x ∈ P.atoms, P.q x * |coeff k (F (M.read x))|^1 ≤ K
      simp only [pow_one]
      exact le_of_sq_le_sq ((Refine.square P.right hm (fun x => |coeff k (F (M.read x))|)).trans
        (h₂.trans (le_self_pow₀ hK (by decide : (2:ℕ) ≠ 0)))) (zero_le_one.trans hK)
    | succ p =>
      rw [h.transfer (fun y => |coeff k (F y)|^(p+2))]
      exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
