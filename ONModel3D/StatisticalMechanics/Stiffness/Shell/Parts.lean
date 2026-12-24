module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Pool
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Cutoff
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Terms
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Bond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summation by parts for the antisymmetric part of the rates. The differences fall
on the cutoff, or on the values at the representatives of two parallel bonds,
continuity/scalar-variance/shell.md (17) and continuity/variable.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

section Sum

variable {B S : Finset Site} {f h : Site → ℝ}

theorem sum_shift (e : Site) (hS : ∀ x ∈ S, x ∈ B ∧ x - e ∈ B) {g : Site → ℝ}
    (hg : ∀ x ∉ S, g x = 0) : ∑ x ∈ B, g x = ∑ x ∈ B, g (x + e) := by
  have h1 : ∑ x ∈ S, g x = ∑ x ∈ B, g x :=
    Finset.sum_subset (fun x hx => (hS x hx).1) fun x _ hx => hg x hx
  have h2 := Finset.sum_map S (Equiv.subRight e).toEmbedding fun x => g (x + e)
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel] at h2
  rw [← h1, ← h2]
  refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => hg _ fun h => hx ?_
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact (hS z hz).2
  · exact Finset.mem_map.mpr ⟨_, h, add_sub_cancel_right x _⟩

/-- A sum against a divergence. -/
theorem sum_divergence (M : ℕ) (f : Site → ℝ)
    (hS : ∀ x ∈ S, x ∈ B ∧ ∀ j : Fin 3, x - Pi.single j 1 ∈ B) (h0 : ∀ x ∉ S, h x = 0) :
    ∑ x ∈ B, f x * h x = ∑ j : Fin 3, ∑ x ∈ B, potentialField M j f x *
      (h x - h (x + Pi.single j 1)) + ∑ x ∈ B, pool (side M 0) f x * h x := by
  have h1 (x : Site) : f x * h x = ∑ j : Fin 3, (potentialField M j f x * h x -
      potentialField M j f (x - Pi.single j 1) * h x) + pool (side M 0) f x * h x := by
    conv_lhs => rw [eq_divergence M f x]
    rw [add_mul, Finset.sum_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => sub_mul _ _ _)
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  have h2 : ∑ x ∈ B, potentialField M j f (x - Pi.single j 1) * h x =
      ∑ x ∈ B, potentialField M j f (x + Pi.single j 1 - Pi.single j 1) * h (x + Pi.single j 1) :=
    sum_shift (B := B) (S := S) (Pi.single j 1) (fun x hx => ⟨(hS x hx).1, (hS x hx).2 j⟩)
      (g := fun x => potentialField M j f (x - Pi.single j 1) * h x)
        fun x hx => by rw [h0 x hx, mul_zero]
  simp only [add_sub_cancel_right] at h2
  rw [Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm

end Sum

section Flux

variable {l : ℕ} {K : ℝ} {φ V : Site → ℝ} {w : LatticeBond → ℝ}

/-- The change of the cutoff at a bond times the square at its representative. -/
def flux (φ : Site → ℝ) (w : LatticeBond → ℝ) (k : Fin 3) (x : Site) : ℝ :=
  (φ (x + Pi.single k 1) - φ x) * w (x, k) ^ 2

theorem Mild.enorm_first (h : Mild l K φ) (hl : 1 ≤ l) (x : Site) (k : Fin 3) :
    ‖φ (x + Pi.single k 1) - φ x‖ₑ ≤ ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ := by
  rw [Real.eNorm_eq_ofReal_abs, inv_eq hl, ← ENNReal.ofReal_mul h.nonneg, ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal (h.first x k)

theorem Mild.enorm_second (h : Mild l K φ) (hl : 1 ≤ l) (x : Site) (k j : Fin 3) :
    ‖(φ (x + Pi.single k 1) - φ x) -
      (φ (x + Pi.single j 1 + Pi.single k 1) - φ (x + Pi.single j 1))‖ₑ ≤
        ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ ^ 2 := by
  rw [Real.eNorm_eq_ofReal_abs, inv_eq hl, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul h.nonneg]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) ((h.second x j k).trans (le_of_eq ?_)))
  · rw [← abs_neg]
    congr 1
    ring
  · rw [inv_pow, div_eq_mul_inv]

theorem enorm_sq (x : ℝ) : ‖x ^ 2‖ₑ = ‖x‖ₑ ^ (2:ℝ) := by rw [eNorm_pow, ENNReal.rpow_two]

/-- The size of the flux. -/
theorem flux_le (h : Mild l K φ) (hl : 1 ≤ l) (w : LatticeBond → ℝ) (V : Site → ℝ) (k : Fin 3)
    (x : Site) : ‖flux φ w k x‖ₑ ≤ ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ *
      (2 * (‖V x‖ₑ ^ (2:ℝ) + ‖w (x, k) - V x‖ₑ ^ (2:ℝ))) := by
  rw [flux, eNorm_mul, enorm_sq]
  exact mul_le_mul' (h.enorm_first hl x k) (enorm_sq_le _ _)

/-- The difference of two squares near a third value. -/
theorem enorm_square_sub_le (a b v : ℝ) : ‖a ^ 2 - b ^ 2‖ₑ ≤
    2 * (‖a - b‖ₑ * ‖v‖ₑ) + 2 * (‖a - v‖ₑ ^ (2:ℝ) + ‖b - v‖ₑ ^ (2:ℝ)) := by
  have h1 : a ^ 2 - b ^ 2 = 2 * ((a - b) * v) + (a - b) * ((a - v) + (b - v)) := by ring
  have h2 : ‖(a - b) * ((a - v) + (b - v))‖ₑ ≤ 2 * (‖a - v‖ₑ ^ (2:ℝ) + ‖b - v‖ₑ ^ (2:ℝ)) := by
    rw [← ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a - v), sq_nonneg (b - v)]
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) h2)
  rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_two, ENNReal.ofReal_ofNat]

/-- The difference of two parallel fluxes. -/
theorem flux_sub_le (h : Mild l K φ) (hl : 1 ≤ l) (w : LatticeBond → ℝ) (V : Site → ℝ)
    (k j : Fin 3) (x : Site) : ‖flux φ w k x - flux φ w k (x + Pi.single j 1)‖ₑ ≤
      ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ ^ 2 * (2 * (‖V x‖ₑ ^ (2:ℝ) + ‖w (x, k) - V x‖ₑ ^ (2:ℝ))) +
        ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ * (2 * (‖w (x, k) - w (x + Pi.single j 1, k)‖ₑ * ‖V x‖ₑ) +
          2 * (‖w (x, k) - V x‖ₑ ^ (2:ℝ) + ‖w (x + Pi.single j 1, k) - V x‖ₑ ^ (2:ℝ))) := by
  have h1 : flux φ w k x - flux φ w k (x + Pi.single j 1) =
      ((φ (x + Pi.single k 1) - φ x) -
        (φ (x + Pi.single j 1 + Pi.single k 1) - φ (x + Pi.single j 1))) * w (x, k) ^ 2 +
      (φ (x + Pi.single j 1 + Pi.single k 1) - φ (x + Pi.single j 1)) *
        (w (x, k) ^ 2 - w (x + Pi.single j 1, k) ^ 2) := by
    rw [flux, flux]
    ring
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_mul, enorm_sq]
    exact mul_le_mul' (h.enorm_second hl x k j) (enorm_sq_le _ _)
  · rw [eNorm_mul]
    exact mul_le_mul' (h.enorm_first hl _ k) (enorm_square_sub_le _ _ _)

/-- The weighted squares at the ends and the square at one of the ends. -/
theorem abs_replace_le {a b u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w = u ∨ w = v) :
    |a * u ^ 2 - b * v ^ 2 - (a - b) * w ^ 2| ≤ (a + b) * |v - u| * (2 * |w| + |v - u|) := by
  have h1 : 0 ≤ |v - u| := abs_nonneg _
  have h2 : 0 ≤ |w| := abs_nonneg _
  have key (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ a + b) : c * |u ^ 2 - v ^ 2| ≤
      (a + b) * |v - u| * (2 * |w| + |v - u|) := by
    have h3 : |u ^ 2 - v ^ 2| ≤ |v - u| * (2 * |w| + |v - u|) := by
      have e : u ^ 2 - v ^ 2 = -((v - u) * (v + u)) := by ring
      rw [e, abs_neg, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ h1
      rcases hw with rfl | rfl
      · have e : v + w = 2 * w + (v - w) := by ring
        rw [e]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two])
      · have e : w + u = 2 * w - (w - u) := by ring
        rw [e]
        exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_two])
    rw [mul_assoc]
    exact mul_le_mul hc' h3 (abs_nonneg _) (by linarith)
  rcases hw with rfl | rfl
  · have e : a * w ^ 2 - b * v ^ 2 - (a - b) * w ^ 2 = b * (w ^ 2 - v ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg hb]
    exact key b hb (by linarith)
  · have e : a * u ^ 2 - b * w ^ 2 - (a - b) * w ^ 2 = a * (u ^ 2 - w ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg ha]
    exact key a ha (by linarith)

end Flux

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
