module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Parts
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Stream
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The change of the cutoff times the difference of the weighted squares, in one
environment. It is a sum of three kinds of terms: slopes at the bonds, the field
of the current against the differences of the flux, and the small mean of the
current against the flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent mem_adjacent)
open Walk (pot rate)
open Stiffness.Compact (conductance bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t K : ℝ} {E : Axes N} {n R l : ℕ} {Q : Finset Site} {g φ : Site → ℝ}

theorem target_adjacent (e : LatticeBond) : target e ∈ adjacent e.1 ∧ e.1 ∈ adjacent (target e) :=
  ⟨mem_adjacent.mpr ⟨e.2, .inl rfl⟩, mem_adjacent.mpr ⟨e.2, .inr (add_sub_cancel_right _ _).symm⟩⟩

theorem rate_bond (β : ℝ) (E : Axes N) (e : LatticeBond) (σ : SpinConfiguration N) :
    conductance β E e σ = rate β E (target e) e.1 σ + rate β E e.1 (target e) σ ∧
      drift β E e σ = rate β E (target e) e.1 σ - rate β E e.1 (target e) σ := by
  rw [rate, rate, ite_eq_left (target_adjacent e).1, ite_eq_left (target_adjacent e).2, drift]
  change β * _ = _ ∧ _
  constructor <;> ring

/-- The part of the change which the energy pays. -/
def slip (β : ℝ) (E : Axes N) (n R : ℕ) (Q : Finset Site) (g φ : Site → ℝ) (e : LatticeBond)
    (σ : SpinConfiguration N) : ℝ :=
  stir β R E Q g φ e σ - drift β E e σ * flux φ (fun e => posted β E n R Q g e σ) e.2 e.1

theorem slip_le (hβ : 0 ≤ β) (h : Mild l K φ) (hl : 1 ≤ l) (n R : ℕ) (Q : Finset Site)
    (g : Site → ℝ) (x : Site) (k : Fin 3) (σ : SpinConfiguration N) :
    ‖slip β E n R Q g φ (x, k) σ‖ₑ ≤ ENNReal.ofReal K * (l:ℝ≥0∞)⁻¹ *
      (2 * (ENNReal.ofReal (conductance β E (x, k) σ) *
        (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ *
          ‖posted β E n R Q g (x, k) σ‖ₑ)) +
            rise (conductance β E) (fun x => bulk β E R Q g x σ) (x, k) σ) := by
  let e : LatticeBond := (x, k)
  let a := rate β E (target e) e.1 σ
  let b := rate β E e.1 (target e) σ
  let u := bulk β E R Q g x σ
  let v := bulk β E R Q g (target e) σ
  let w := posted β E n R Q g e σ
  obtain ⟨hc, hd⟩ := rate_bond β E e σ
  have ha : 0 ≤ a := (rate_mem hβ E _ _ σ).1
  have hb : 0 ≤ b := (rate_mem hβ E _ _ σ).1
  have hw : w = u ∨ w = v := by
    rcases agent_member (β := β) (E := E) (n := n) e σ with h1 | h1
    · exact .inl (congrArg (fun y => bulk β E R Q g y σ) h1)
    · exact .inr (congrArg (fun y => bulk β E R Q g y σ) h1)
  have h1 : slip β E n R Q g φ e σ =
      (φ (x + Pi.single k 1) - φ x) * (a * u ^ 2 - b * v ^ 2 - (a - b) * w ^ 2) := by
    rw [slip, stir, flux, hd]
    change (φ (x + Pi.single k 1) - φ x) * (a * u ^ 2 - b * v ^ 2) -
      (a - b) * ((φ (x + Pi.single k 1) - φ x) * w ^ 2) = _
    ring
  have h2 := abs_replace_le (v := v) ha hb hw
  change ‖slip β E n R Q g φ e σ‖ₑ ≤ _
  rw [h1, eNorm_mul]
  refine mul_le_mul' (h.enorm_first hl x k) ?_
  have hc0 : 0 ≤ a + b := add_nonneg ha hb
  have h3 : conductance β E e σ = a + b := hc
  change _ ≤ 2 * (ENNReal.ofReal (conductance β E e σ) * (‖v - u‖ₑ * ‖w‖ₑ)) +
    ENNReal.ofReal (conductance β E e σ * (v - u) ^ 2)
  rw [h3, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
  rw [← sq_abs (v - u)]
  ring

/-- The flux vanishes far away. -/
theorem flux_zero (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 4 * l) (w : LatticeBond → ℝ) (k : Fin 3) {x : Site}
    (hx : x ∉ box (4 * l + 1)) : flux φ w k x = 0 := by
  have key (y : Site) (hy : ∀ i, |x i - y i| ≤ 1) : φ y = 0 := by
    by_contra hn
    refine hx ((Pressure.box_mem_iff _ _).mpr fun i => ?_)
    have h1 := (norm_coordinate y i).trans (hφ y hn)
    have h2 : |y i| ≤ (4 * l : ℕ) := by exact_mod_cast h1
    have h3 := abs_le.mp h2
    have h4 := abs_le.mp (hy i)
    push_cast at h3 ⊢
    omega
  rw [flux, key x fun i => by simp, key (x + Pi.single k 1) fun i => ?_, sub_zero, zero_mul]
  rw [Pi.add_apply, sub_add_cancel_left, abs_neg]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

theorem inside (hl : 1 ≤ l) : ∀ x ∈ box (4 * l + 1), x ∈ box (6 * l) ∧
    ∀ j : Fin 3, x - Pi.single j 1 ∈ box (6 * l) := by
  intro x hx
  have h1 := (Pressure.box_mem_iff _ _).mp hx
  refine ⟨(Pressure.box_mem_iff _ _).mpr fun i => ?_, fun j => (Pressure.box_mem_iff _ _).mpr
    fun i => ?_⟩
  · have := h1 i
    push_cast at this ⊢
    omega
  · have := h1 i
    have h2 : (Pi.single j 1 : Site) i = 0 ∨ (Pi.single j 1 : Site) i = 1 := by
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [Pi.sub_apply]
    push_cast at this ⊢
    rcases h2 with h2 | h2 <;> rw [h2] <;> omega

/-- The change as a sum over the three kinds of terms. -/
theorem sum_stir (hl : 1 ≤ l) (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 4 * l) (M n R : ℕ) (Q : Finset Site)
    (g : Site → ℝ) (σ : SpinConfiguration N) :
    ∑ e ∈ box (6 * l) ×ˢ (Finset.univ : Finset (Fin 3)), stir β R E Q g φ e σ =
      ∑ k : Fin 3, (∑ x ∈ box (6 * l), slip β E n R Q g φ (x, k) σ +
        (∑ j : Fin 3, ∑ x ∈ box (6 * l), potentialField M j (fun x => drift β E (x, k) σ) x *
          (flux φ (fun e => posted β E n R Q g e σ) k x -
            flux φ (fun e => posted β E n R Q g e σ) k (x + Pi.single j 1)) +
          ∑ x ∈ box (6 * l), pool (side M 0) (fun x => drift β E (x, k) σ) x *
            flux φ (fun e => posted β E n R Q g e σ) k x)) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_divergence M (fun x => drift β E (x, k) σ) (inside hl)
    (fun x hx => flux_zero hφ _ k hx), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (sub_add_cancel _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
