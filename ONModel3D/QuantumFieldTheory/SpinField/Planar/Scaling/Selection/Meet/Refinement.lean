module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Algebra.Order.Field.GeomSum

/-! Replace the chosen depth by the actual depth one level at a time.
A separate exponential margin is available for each fixed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι T : Type*} [NormedAddCommGroup T] {l : Filter ι} {a : ι → ℝ}

/-- A single refinement of the chosen degree at each intervening depth.
The final discrepancy allows for the actual zeroth coefficient being
measured directly at the base. -/
def Refines (c K : ℝ) (J : ℕ) (v z : T) : Prop :=
  ∃ n ≥ J, ∃ p : ℕ → T, p J = v ∧ ‖p n - z‖ ≤ K * exp (-c * n) ∧
    ∀ j ∈ Ico J n, ‖p j - p (j+1)‖ ≤ K * exp (-c * j)

theorem Refines.bound {c K : ℝ} {J : ℕ} {v z : T} (h : Refines c K J v z)
    (hc : 0 < c) (hK : 0 ≤ K) :
    ‖v - z‖ ≤ (K / (1 - exp (-c)) + K) * exp (-c * J) := by
  obtain ⟨n, hn, p, rfl, he, hs⟩ := h
  have hr : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hp : dist (p J) (p n) ≤ ∑ j ∈ Ico J n, K * exp (-c) ^ j := by
    apply dist_le_Ico_sum_of_dist_le hn
    intro j hj hj'
    rw [dist_eq_norm, ← Real.exp_natCast_mul, mul_comm (j:ℝ)]
    exact hs j (mem_Ico.mpr ⟨hj, hj'⟩)
  rw [← mul_sum] at hp
  rw [← dist_eq_norm, add_mul]
  refine (dist_triangle _ (p n) _).trans (add_le_add (hp.trans ?_) ?_)
  · rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm (-c) (J:ℝ), Real.exp_natCast_mul]
    exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (exp_pos _).le hr) hK
  rw [dist_eq_norm]
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hn) (neg_nonpos.mpr hc.le))) hK)

/-- A depth margin uniform only at the chosen degree. -/
def Adjacent (l : Filter ι) (a : ι → ℝ) (v : ℕ → ι → T) (z : ι → T) : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ D in atTop, ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
    Refines c K (depth a D s) (v D s) (z s)

theorem Adjacent.accurate {v : ℕ → ι → T} {z : ι → T} (h : Adjacent l a v z)
    (ha : PositiveScale l a) (R : ℕ) :
    ∀ᶠ D in atTop, (fun s => v D s - z s) =O[l] fun s => a s ^ R := by
  obtain ⟨c, hc, he⟩ := h
  filter_upwards [he, ha.decay (J := fun D s => depth a D s) hc (lower_depth a) R]
    with D hD hR
  obtain ⟨K, hK, hk⟩ := hD
  refine IsBigO.trans (IsBigO.of_bound (K / (1 - exp (-c)) + K) ?_) hR
  filter_upwards [hk] with s hs
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact hs.bound hc hK

/-- A stronger fixed weight leaves an exponentially small tail after
cutting out the graphs of complexity above B logarithmic windows. -/
def Reserve (l : Filter ι) (a : ι → ℝ) (u : ℕ → ι → T) : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ B : ℕ in atTop, u B =O[l] fun s => exp (-c * (B * window a s))

theorem Reserve.accurate {u : ℕ → ι → T} (h : Reserve l a u)
    (ha : PositiveScale l a) (R : ℕ) :
    ∀ᶠ B in atTop, u B =O[l] fun s => a s ^ R := by
  obtain ⟨c, hc, he⟩ := h
  filter_upwards [he, ha.decay (J := fun B s => B * window a s) hc (fun _ _ => le_rfl) R]
    with B hB hR
  exact hB.trans hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
