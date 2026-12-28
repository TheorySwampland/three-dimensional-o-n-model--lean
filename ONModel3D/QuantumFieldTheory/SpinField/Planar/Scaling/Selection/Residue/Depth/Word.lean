module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Root
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring

/-! On a bounded family of true magnetic words cancel any fixed
number of separately normalized legs. Only their two-point estimates
and the unnormalized numerator need be compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Finset PowerSeries
open scoped Topology

variable {ι σ : Type*} {l : Filter σ} {m : ℕ}
  {p q r : σ → PowerSeries ℝ}

def Matches (l : Filter σ) (m : ℕ) (p q : σ → PowerSeries ℝ) : Prop :=
  ∀ k ≤ m, Tendsto (fun s => coeff k (p s) - coeff k (q s)) l (𝓝 0)

def Bounded (l : Filter σ) (m : ℕ) (q : σ → PowerSeries ℝ) : Prop :=
  ∀ k ≤ m, IsBoundedUnder (· ≤ ·) l (fun s => ‖coeff k (q s)‖)

theorem UnitLimit.mul (hp : UnitLimit l m p) (hq : UnitLimit l m q) :
    UnitLimit l m (fun s => p s * q s) := by
  intro k hk
  rw [← one_mul (1 : PowerSeries ℝ)]
  simp only [coeff_mul]
  apply tendsto_finsetSum
  intro i hi
  have hi' := mem_antidiagonal.mp hi
  exact (hp _ (by omega)).mul (hq _ (by omega))

theorem UnitLimit.product {f : ι → σ → PowerSeries ℝ}
    (h : ∀ i, UnitLimit l m (f i)) (s : Finset ι) :
    UnitLimit l m (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact fun _ _ => tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using (h i).mul ih

private theorem bound {x y : σ → ℝ} (h : Tendsto (fun s => x s - y s) l (𝓝 0))
    (hy : IsBoundedUnder (· ≤ ·) l (fun s => ‖y s‖)) :
    IsBoundedUnder (· ≤ ·) l (fun s => ‖x s‖) := by
  obtain ⟨C, hc⟩ := hy
  refine ⟨1+C, eventually_map.mpr ?_⟩
  filter_upwards [h.norm.eventually_le_const (show ‖(0:ℝ)‖ < 1 by simp), eventually_map.mp hc] with s hx ht
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hx ht)

private theorem split (p q : PowerSeries ℝ) (k : ℕ) :
    coeff k (p*q) = coeff 0 p * coeff k q +
      ∑ i ∈ range k, coeff (i+1) p * coeff (k-(i+1)) q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
    Nat.sub_zero, add_comm]

theorem Matches.cancel (h : Matches l m (fun s => r s * p s) q)
    (hr : UnitLimit l m r) (hq : Bounded l m q) : Matches l m p q := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ht : Tendsto
        (fun s => ∑ i ∈ range k, coeff (i+1) (r s) * coeff (k-(i+1)) (p s)) l (𝓝 0) := by
      rw [← show (∑ _i ∈ range k, (0:ℝ)) = 0 from sum_const_zero]
      apply tendsto_finsetSum
      intro i hi
      have hi' := mem_range.mp hi
      exact (hr.positive i (by omega)).op_zero_isBoundedUnder_le
        (bound (ih (k-(i+1)) (by omega) (by omega)) (hq _ (by omega)))
        (· * ·) (fun _ _ => (norm_mul _ _).le)
    have hu := (tendsto_sub_nhds_zero_iff.mpr hr.constant).op_zero_isBoundedUnder_le
      (hq _ hk) (· * ·) (fun _ _ => (norm_mul _ _).le)
    apply cancel_limit one_ne_zero hr.constant
    have hv := ((h _ hk).sub ht).sub hu
    rw [sub_zero, sub_zero] at hv
    exact hv.congr fun s => by rw [split]; ring

theorem normalized [Fintype ι] {u : ι → σ → PowerSeries ℝ}
    (hu : ∀ i, ∀ᶠ s in l, 0 ≤ coeff 0 (u i s))
    (hs : ∀ i, UnitLimit l m (fun s => u i s ^ 2))
    (hn : Matches l m (fun s => (∏ i, u i s) * p s) q) (hq : Bounded l m q) :
    Matches l m p q :=
  hn.cancel (UnitLimit.product (fun i => root (hu i) (hs i)) univ) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
