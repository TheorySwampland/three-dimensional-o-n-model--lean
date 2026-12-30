module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested
import Mathlib.Tactic.Positivity

/-! On a selected sequence, bounds at countably many fixed walls
control every positive physical radius. This permits any finite
number of local insertions in the same holomorphic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

def fraction (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem fraction_mem (n : ℕ) : fraction n ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold fraction; positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left
    (Nat.cast_nonneg _))⟩

theorem fraction_limit : Tendsto fraction atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def width (n N : ℕ) := ⌊fraction n * N⌋₊

theorem vanishing_width {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Tendsto (fun j => (mesh (N j)).val * (width j (N j) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun j =>
    mul_nonneg (mesh (N j)).property.le (Nat.cast_nonneg _)) ?_ fraction_limit
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  have hp := (fraction_mem j).1
  rw [mesh_val hj, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hj)]
  exact Nat.floor_le (by positivity)

theorem priced_at_radius {N : ℕ → ℕ} {X : ℕ → Observable}
    (ht : Current.BoundedTwist) (hn : Tendsto N atTop atTop)
    (hx : ∀ n, ∃ B > 0, Priced atTop (fun j => width n (N j)) X B)
    {r : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun j => (mesh (N j)).val * (r j : ℝ)) atTop (𝓝 b)) :
    ∃ C > 0, ∀ᶠ j in atTop, prediction (X j) (r j) ≤ C := by
  obtain ⟨n, hn'⟩ := (fraction_limit.eventually_lt_const hb).exists
  obtain ⟨B, hB, hp⟩ := hx n
  obtain ⟨D, hD, hd⟩ := predictionComparison ht
  have hf := (fraction_mem n).1
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  filter_upwards [hp, (Gap.fraction_grows hn hf).eventually hd,
    hn.eventually_gt_atTop 0, hr.eventually_const_le hn'] with j hj hc hN hR
  rw [mesh_val hN, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hN)] at hR
  have hw : width n (N j) ≤ r j := Nat.cast_le.mp
    ((Nat.floor_le (mul_nonneg hf.le (Nat.cast_nonneg _))).trans hR)
  exact (hc _ hj.1 hj.2.1 _ hw).trans (mul_le_mul_of_nonneg_left hj.2.2 hD.le)

variable {m : ℕ} {N : ℕ → ℕ} {X : ℕ → Fin m → Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def product (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℕ → Fin m → Observable)
    (j : ℕ) := Transfer.productWord ν (X j)

theorem selected_charts (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto N atTop atTop)
    (hs : ∀ j i, IsBoundedObservable (X j i) ∧
      DependsOn (X j i) (box (width j (N j)) : Set Site))
    (hp : ∀ n i, ∃ B > 0, Priced atTop (fun j => width n (N j)) (fun j => X j i) B) :
    Difference.HasCharts (mesh ∘ N) (product ν X) := by
  have hv := vanishing_width hn
  have ha : Vanishing (mesh ∘ N) := mesh_vanishing.comp hn
  have hX (j i) := (hs j i).1
  have hw (j i) := (hs j i).2
  have hb : Transfer.SquareBound ν (mesh ∘ N) X := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν ht) ha hX ?_ ?_
    · intro b r h₀ hr
      filter_upwards [hv.eventually_lt hr h₀] with j hj i
      have hle : width j (N j) ≤ r j :=
        Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (mesh (N j)).property)
      exact (hw j i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hle))
    exact fun {_ _} h₀ hr i => priced_at_radius ht hn (fun n => hp n i) h₀ hr
  exact (hb.cutFamily (NonGaussian.Threshold.reflected hν).1 ha hX hv hw).hasCharts ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
