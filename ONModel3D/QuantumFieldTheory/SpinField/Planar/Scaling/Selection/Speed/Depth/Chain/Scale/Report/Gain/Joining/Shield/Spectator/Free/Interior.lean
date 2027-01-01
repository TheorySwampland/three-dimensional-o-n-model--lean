module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit separated lattice boxes inside a prescribed outer wall. The centers may move with the mesh and each box retains its own radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian Filter Network
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Construction (boxWord dist_position_le)
open Stress.Fixed.Gap.Compact (ApartAt)
open Equator.Rigid (axialUnit)
open scoped Topology Classical

variable {a : ℕ → Spacing} {d : ℕ → ℕ} {R : ℝ}
    {n : ℕ} {x : Config 2 n} {y : ℕ → Fin n → Site}
    {r : Fin n → ℝ} {q : ℕ → Fin n → ℕ}

theorem separated (hy : ∀ i, Tendsto (fun k => position (a k) (y k i)) atTop (𝓝 (x i)))
    (hq : ∀ i, Tendsto (fun k => (a k).val * (q k i : ℝ)) atTop (𝓝 (r i)))
    (hd : Pairwise fun i j => 10 * (r i + r j) < dist (x i) (x j)) :
    ∀ᶠ k in atTop, ApartAt (y k) (q k) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ hne => (hne h).elim
  filter_upwards [(((hq i).add (hq j)).const_mul 10).eventually_lt ((hy i).dist (hy j)) (hd h)]
    with k hk _
  apply (mul_lt_mul_iff_right₀ (a k).property).mp
  refine lt_of_eq_of_lt ?_ (hk.trans_le (dist_position_le _ _ _))
  ring

theorem contained (ha : Vanishing a)
    (hy : ∀ i, Tendsto (fun k => position (a k) (y k i)) atTop (𝓝 (x i)))
    (hq : ∀ i, Tendsto (fun k => (a k).val * (q k i : ℝ)) atTop (𝓝 (r i)))
    (hR : Tendsto (fun k => (a k).val * (d k : ℝ)) atTop (𝓝 R))
    (hi : ∀ i, ‖x i‖ + 4 * r i < R) :
    ∀ᶠ k in atTop, ∀ i, StatisticalMechanics.move (y k i) (box (4 * q k i)) ⊆ box (d k - 1) := by
  refine eventually_all.mpr fun i => ?_
  have ht := ((hy i).norm.add ((hq i).const_mul 4)).add ha
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt hR (hi i)] with k hk
  have hm : ‖position (a k) (y k i)‖ = (a k).val * ‖y k i‖ := norm_sample_site _ _
  rw [hm] at hk
  have hw : ‖y k i‖ + 4 * (q k i : ℝ) + 1 < d k := by
    apply (mul_lt_mul_iff_right₀ (a k).property).mp
    exact lt_of_eq_of_lt (by ring) hk
  rintro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  have hu' := mem_box_norm.mp hu
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu'
  have hp : 1 ≤ d k := Nat.cast_pos.mp ((show (0:ℝ) ≤ ‖y k i‖ + 4 * (q k i : ℝ) + 1 by
    positivity).trans_lt hw)
  apply mem_box_norm.mpr
  rw [Nat.cast_sub hp,Nat.cast_one]
  exact (norm_add_le (y k i) u).trans (by linarith only [hu',hw])

theorem radii (hx : Function.Injective x) (hr : ∀ i, ‖x i‖ < R) :
    ∃ t > (0:ℝ), (∀ i, ‖x i‖ + 4*t < R) ∧
      Pairwise fun i j => 10*(t+t) < dist (x i) (x j) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ‖x i‖ + 4*t < R :=
    eventually_all.mpr fun i => ((h₀.const_mul 4).const_add ‖x i‖).eventually_lt_const
      (by simpa only [mul_zero,add_zero] using hr i)
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), Pairwise fun i j => 10*(t+t) < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ hn => (hn h).elim
    exact (((h₀.add h₀).const_mul 10).eventually_lt_const
      (by simpa only [add_zero,mul_zero] using dist_pos.mpr (hx.ne h))).mono fun _ ht _ => ht
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (h₁.and h₂)).exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
