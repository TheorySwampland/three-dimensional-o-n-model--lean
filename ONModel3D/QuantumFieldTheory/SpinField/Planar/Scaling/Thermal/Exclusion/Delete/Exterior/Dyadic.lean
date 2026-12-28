module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Stability

/-! Adjacent dyadic changes of the point preparation can be summed
after taking the lattice limit for each finite string of widths. The
same bound controls any choice of unit dual wall tests along it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
variable {W : ℝ → ℕ → ι → Wall.Observable} {y : ℝ} {u : ℕ → ℝ}

theorem stable_of_summable (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : 0 < s) (hy : 0 < y) (d : ℝ) (hu : Summable u)
    (h : ∀ᶠ k in atTop, ∀ᶠ j in l,
      Change (W y (k + 1) j) (W y k j) ⌊s * N j⌋₊ (u k)) :
    Stable l atTop N W d s y := by
  obtain ⟨B,hB,hb⟩ := change_bound ht hy d
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have hq := (tendsto_nat_floor_mul_atTop _ hs).comp hn
  intro δ hδ
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hu.hasSum.tendsto_sum_nat.cauchySeq
    (δ / B) (by positivity)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop K] with p hp hp'
  filter_upwards [eventually_ge_atTop p] with q hqp
  have hsum : ∑ k ∈ Finset.Ico p q, u k ≤ δ / B := by
    have hd := hM q (hp.trans hqp) p hp
    rw [Real.dist_eq] at hd
    rw [Finset.sum_Ico_eq_sub _ hqp]
    exact (le_abs_self _).trans hd.le
  filter_upwards [hq.eventually (eventually_ge_atTop 2),
    (eventually_all_finset (Finset.Ico p q)).mpr
      (fun k hk => hK k (hp'.trans (Finset.mem_Ico.mp hk).1))] with j hj hi F hF
  rw [abs_sub_comm,← Finset.sum_Ico_sub (fun k => evaluate W d y k j F) hqp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| le_trans ?_
    ((mul_le_mul_of_nonneg_left hsum hB.le).trans_eq (mul_div_cancel₀ _ hB.ne'))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => hb hj (hi k hk) hF

/-- Geometric errors include the usual positive power of the dyadic
point width. The constants may depend on the fixed observation
radius and the fixed distant point. -/
theorem Decay.dyadic (hd : Decay l atTop N W d C L) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hs : 0 < s) (hy : 0 < y) (hL : L * s < y)
    {B ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (h : ∀ᶠ k : ℕ in atTop, ∀ᶠ j in l,
      Change (W y (k + 1) j) (W y k j) ⌊s * N j⌋₊ (B * ρ ^ k))
    {A : ℝ} (ha : C < A) :
    ∀ᶠ k in atTop, ∀ᶠ j in l, ∀ F : Observable, UnitWall ⌊s * N j⌋₊ F →
      |evaluate W d y k j F| ≤ A * s ^ d :=
  hd.uniform hs hy hL (stable_of_summable ht hn hs hy d
    ((summable_geometric_of_lt_one hr hr').mul_left B) h) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
