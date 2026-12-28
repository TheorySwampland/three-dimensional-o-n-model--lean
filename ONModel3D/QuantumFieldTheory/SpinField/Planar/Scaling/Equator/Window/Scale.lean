module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The linear window and exponential loss of the fixed-angle tables.
The table index is chosen before the two visits, so a prescribed tail
threshold may grow arbitrarily fast with the index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter
open scoped Topology

/-- Radius for comparing the current angle with earlier fixed angles. -/
def radius (D : ℝ) (k : ℕ) : ℝ := (D + 2) * k + 5

/-- The lower bound for the derivative at fixed angle is minus this rate. -/
def lossRate (C γ : ℝ) (k : ℕ) : ℝ := C * Real.exp (-γ * k)

theorem tendsto_radius {D : ℝ} (hD : 0 ≤ D) : Tendsto (radius D) atTop atTop :=
  tendsto_atTop_add_const_right atTop 5
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < D + 2 by linarith))

theorem tendsto_loss_radius (C D : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k => lossRate C γ k * radius D k) atTop (𝓝 0) := by
  have h (a : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a γ hγ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((h 1).const_mul (D + 2) |>.add ((h 0).const_mul 5)).const_mul C
  simp only [Function.comp_def, Real.rpow_one, Real.rpow_zero, one_mul,
    mul_zero, add_zero] at ht
  exact ht.congr fun k => by
    dsimp [lossRate, radius]
    ring

/-- The late time threshold can depend on k, and k can depend on the
desired accuracy. A fixed offset is made on the original realization. -/
def ReadingLimit (M : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (u a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ i in atTop, |M k (t i + u) - a| < ε

variable {M : ℕ → ℝ → ℝ} {s t : ℕ → ℝ} {u v x a b y : ℝ}

theorem ReadingLimit.unique (h : ReadingLimit M t u a) (h' : ReadingLimit M t u b) :
    a = b := by
  by_contra hn
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨k, hk, hk'⟩ := ((h _ hp).and (h' _ hp)).exists
  obtain ⟨i, hi, hi'⟩ := (hk.and hk').exists
  rw [abs_sub_comm] at hi
  exact (abs_sub_le a (M k (t i + u)) b).not_gt
    ((add_lt_add hi hi').trans_eq (add_halves _))

theorem ReadingLimit.comp (h : ReadingLimit M t u a) {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) : ReadingLimit M (t ∘ j) u a :=
  fun ε hε => (h ε hε).mono fun _ hk => hj.eventually hk

/-- The iterated limsup of the absolute error suffices. Each fixed
table needs its own late upper bound, which may depend on k. -/
theorem ReadingLimit.of_limsup
    (hb : ∀ᶠ k in atTop, IsBoundedUnder (· ≤ ·) atTop (fun i => |M k (t i + u) - a|))
    (h : Tendsto (fun k => limsup (fun i => |M k (t i + u) - a|) atTop) atTop (𝓝 0)) :
    ReadingLimit M t u a := by
  intro ε hε
  filter_upwards [hb, h.eventually_lt_const hε] with k hk hl
  exact eventually_lt_of_limsup_lt hl hk

/-- Two shifted realizations with separated limiting levels give
arbitrarily late visits on each sufficiently fine common table. -/
theorem visits (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hx : ReadingLimit M s u x) (hy : ReadingLimit M t v y) (hxa : x < a) (hby : b < y) :
    ∀ᶠ k in atTop, (∃ᶠ z in atTop, b < M k z) ∧ ∃ᶠ z in atTop, M k z < a := by
  have hs' := tendsto_atTop_add_const_right atTop u hs
  have ht' := tendsto_atTop_add_const_right atTop v ht
  filter_upwards [hx _ (sub_pos.mpr hxa), hy _ (sub_pos.mpr hby)] with k hk hk'
  constructor
  · apply ht'.frequently
    apply Eventually.frequently
    filter_upwards [hk'] with i hi
    linarith only [(abs_lt.mp hi).1]
  · apply hs'.frequently
    apply Eventually.frequently
    filter_upwards [hk] with i hi
    linarith only [(abs_lt.mp hi).2]

/-- Visit the high level first and the low level later on the same table.
The untrimmed interval starts after both the prescribed threshold and k. -/
theorem late_drop (T : ℕ → ℝ)
    (hv : ∀ᶠ k in atTop, (∃ᶠ s in atTop, b < M k s) ∧ ∃ᶠ s in atTop, M k s < a) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop atTop ∧ ∀ᶠ k in atTop,
      0 ≤ u k ∧ T k ≤ u k ∧ u k ≤ v k ∧ b < M k (u k) ∧ M k (v k) < a := by
  have hsel : ∀ᶠ k : ℕ in atTop, ∃ u v : ℝ,
      (k : ℝ) ≤ u ∧ T k ≤ u ∧ u ≤ v ∧ b < M k u ∧ M k v < a := by
    filter_upwards [hv] with k hk
    obtain ⟨u, hu, hhigh⟩ := frequently_atTop.mp hk.1 (max (k : ℝ) (T k))
    obtain ⟨v, huv, hlow⟩ := frequently_atTop.mp hk.2 u
    exact ⟨u, v, (max_le_iff.mp hu).1, (max_le_iff.mp hu).2, huv, hhigh, hlow⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! u v huv using hN
  have hr := eventually_atTop.mpr ⟨N, huv⟩
  exact ⟨u, v, tendsto_atTop_mono' _ (hr.mono fun _ hk => hk.1) tendsto_natCast_atTop_atTop,
    hr.mono fun _ hk => ⟨(Nat.cast_nonneg _).trans hk.1, hk.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
end
