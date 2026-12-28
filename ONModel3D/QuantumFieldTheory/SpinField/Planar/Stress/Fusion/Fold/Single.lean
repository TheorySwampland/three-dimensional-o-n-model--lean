module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Limit

/-!
# A uniform one-leg input for each exterior

The original spin limit accepts every moving representative. This
gives a positive neighborhood of the origin in which the folded
single-leg reading is close to the same continuum value.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c h : ℝ}
    {P N : List (Point 2)}

private theorem uniform {G : ℕ → Site → ℝ} {L : ℝ}
    (hG : ∀ p : ℕ → Site, Tendsto (fun k => point k (p k)) atTop (𝓝 0) →
      Tendsto (fun k => G k (p k)) atTop (𝓝 L)) (hh : 0 < h) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ k in atTop, ∀ p, ‖point k p‖ ≤ ζ → |G k p - L| ≤ h := by
  by_contra hn
  have hbad (j : ℕ) : ∃ k ≥ j, ∃ p, ‖point k p‖ ≤ 1 / ((j : ℝ) + 1) ∧ h < |G k p - L| := by
    by_contra hgood
    push Not at hgood
    exact hn ⟨1 / ((j : ℝ) + 1), by positivity, eventually_atTop.mpr ⟨j, hgood⟩⟩
  choose m hm p hp he using hbad
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop ht
  let ρ := m ∘ φ
  have hρ : StrictMono ρ := hmono
  let q := Function.extend ρ (p ∘ φ) (fun k => index k 0)
  have hq (j : ℕ) : q (ρ j) = p (φ j) := hρ.injective.extend_apply _ _ _
  have hlim : Tendsto (fun k => point k (q k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (ρ N), Metric.tendsto_nhds.mp (representative_limit 0)
      ε hε] with k hk hg
    by_cases hk' : ∃ j, ρ j = k
    · obtain ⟨j, rfl⟩ := hk'
      rw [hq, dist_zero_right]
      exact (hp (φ j)).trans_lt (hN j (hρ.le_iff_le.mp hk))
    · rw [show q k = index k 0 from Function.extend_apply' _ _ k hk']
      exact hg
  obtain ⟨j, hj⟩ := (hρ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp (hG q hlim) h hh)).exists
  rw [Real.dist_eq, hq] at hj
  exact (he (φ j)).not_ge hj.le

theorem single_limit (hc : Channel ν z K Δ c) (hs : (0 :: (P ++ N)).Nodup)
    (R : ℝ) (p : ℕ → Site) (hp : Tendsto (fun k => point k (p k)) atTop (𝓝 0)) :
    Tendsto (fun k => singleAt Stack.empty ν z k (homogeneous Δ) R
      (P.map (index k)) (N.map (index k)) (p k)) atTop
      (𝓝 (value (reading K c) [0] [] P N / factor Δ R ^ N.length)) := by
  classical
  let x := fun (k : ℕ) (y : Point 2) => if y = 0 then p k else index k y
  have hx (y : Point 2) : Tendsto (fun k => point k (x k y)) atTop (𝓝 y) := by
    by_cases h : y = 0
    · subst y
      simpa only [x, ite_true] using hp
    simpa only [x, h, ite_false] using representative_limit y
  have he (k : ℕ) (L : List (Point 2)) (hl : L ⊆ P ++ N) :
      L.map (x k) = L.map (index k) := by
    refine List.map_congr_left fun y hy => ?_
    have hn : y ≠ 0 := by
      rintro rfl
      exact (List.nodup_cons.mp hs).1 (hl hy)
    exact ite_eq_right hn
  have hi : (([0] ++ P) ++ ([] ++ N)).Nodup := hs
  refine ((limit hc hi hx).div_const (factor Δ R ^ N.length)).congr fun k => ?_
  rw [single_empty hc.regular.free, List.length_map,
    he k P (List.subset_append_left _ _), he k N (List.subset_append_right _ _)]
  simp only [List.map_cons, List.map_nil, x, ite_true]
  rfl

theorem single_uniform (hc : Channel ν z K Δ c) (hs : (0 :: (P ++ N)).Nodup)
    (R : ℝ) (hh : 0 < h) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ k in atTop, ∀ p, ‖point k p‖ ≤ ζ →
      |singleAt Stack.empty ν z k (homogeneous Δ) R
        (P.map (index k)) (N.map (index k)) p -
          value (reading K c) [0] [] P N / factor Δ R ^ N.length| ≤ h :=
  uniform (single_limit hc hs R) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
