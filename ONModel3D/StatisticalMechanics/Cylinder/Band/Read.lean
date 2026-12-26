module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Radius
import Mathlib.Tactic

/-! Limit of the finite time period for a fixed width. The test is a
finite cosine series, so only finitely many two-point limits are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Filter MeasureTheory Finset
open Increment (wave radius)
open Periodic (T law)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β δ u v : ℝ} {a : ℕ →₀ ℝ} {d k : ℕ}

theorem sum_site (N : ℕ+) (n : ℕ) [NeZero n] (β : ℝ) (x : Square L) (j : ℕ) :
    (∑ i : Fin N, site (L := L) β i ((j : ZMod n),x 0,x 1)) =
      ∫ σ, ⟪(Periodic.slice 0 σ 0).val,(Periodic.slice (j : ZMod n) σ x).val⟫_ℝ
        ∂law N L β n := by
  have hi (i : Fin N) : Integrable
      (fun σ => (σ 0).val i * (σ (j,x 0,x 1)).val i) (law N L β n) :=
    ((continuous_site i 0).mul (continuous_site i _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold site
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [Periodic.slice,PiLp.inner_apply,Real.inner_apply]
  rfl

theorem response_limit (N : ℕ+) (hβ : 0 ≤ β) (x : Square L) (a : ℕ →₀ ℝ) :
    Tendsto (fun n : ℕ+ => ∑ i : Fin N, response L n.val β i (x 0) (x 1) a) atTop
      (𝓝 (Increment.read N L β x a)) := by
  have h := tendsto_finsetSum a.support
    (fun j _ => (Increment.corr_limit N L hβ x j).const_mul (a j))
  refine h.congr fun n => ?_
  unfold response Finsupp.sum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_sum,sum_site]

theorem read_le (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v)
    (x : Square L) (hd : d ≤ radius x) (hk : 0 < k) :
    |Increment.read N L β x a| ≤
      ∑ i : Fin N, (v + u / (4*δ)^k * moment L β i k d) := by
  refine le_of_tendsto_of_tendsto' (response_limit N hβ x a).abs
    (tendsto_finsetSum _ (fun i _ =>
      ((moment_limit hβ hk L i d).const_mul (u / (4*δ)^k)).const_add v)) ?_
  intro n
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    radius_bound hβ hL hδ hu hv hA hB x hd i k)

theorem read_zero (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v) (x : Square L) :
    |Increment.read N L β x a| ≤ N.val * (u + v) := by
  refine le_of_tendsto (response_limit N hβ x a).abs <| Eventually.of_forall fun n => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, (u + v) := by
      refine sum_le_sum fun i _ => ?_
      have h := radius_bound (n := n.val) hβ hL hδ hu hv hA hB x (Nat.zero_le _) i 0
      rw [pow_zero,div_one] at h
      exact h.trans ((add_le_add_right
        (mul_le_of_le_one_right hu (finiteMoment_zero L β i 0)) _).trans_eq (add_comm v u))
    _ = _ := by simp [mul_add]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
