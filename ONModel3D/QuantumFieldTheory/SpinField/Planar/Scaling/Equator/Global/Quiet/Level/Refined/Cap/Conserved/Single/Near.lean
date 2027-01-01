module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Uniformity in a neighborhood of any separated pair follows from the moving lattice pair estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Thermal.Bond (price)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {u : ℕ → ℕ} {a : ℕ → Spacing} {x y : Point 2}
variable (d : System Q Δ)

theorem charge_near (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    {x y : Point 2} (hxy : x ≠ y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (price Δ hu).net, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link ν (adjust (chargeUnit d) (probeUnit ν S f)) n i j - powerKernel Δ x y| < ε := by
  have hpos : 0 < 2 * (chargeUnit d).val ^ 2 := mul_pos two_pos (sq_pos_of_pos (chargeUnit d).property)
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  obtain ⟨δ,hδ,hb⟩ := Equator.Magnetic.probe_uniform hν hS hf ![0,0] hi
    (div_pos (half_pos he) hpos)
  have ha := Ratio.tendsto_atBot_of_vanishing (vanishing hu)
  have ht := charge_grid d hν hS hf (vanishing hu) hl hxy
  refine ⟨δ,hδ,eventually_map.mpr ?_⟩
  filter_upwards [ha.eventually hb,(unit_zero hu).eventually_le_const hδ,
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with k hk hu' hn i j hi hj
  let a := mesh (u k)
  have hh := hk ![i,j] ![Collision.cell a x,Collision.cell a y]
    (by intro t; fin_cases t; exact hi; exact hj)
    (by intro t; fin_cases t; exact (rounded_dist _ _).trans hu';
        exact (rounded_dist _ _).trans hu')
  simp only [Equator.Magnetic.pair_formula hν,Matrix.cons_val_zero,Matrix.cons_val_one,
    ite_true] at hh
  have hw := (le_div_iff₀' hpos).mp hh
  rw [← abs_of_pos hpos,← abs_mul] at hw
  have hd : |link ν (adjust (chargeUnit d) (probeUnit ν S f)) (u k) i j -
      grid ν (adjust (chargeUnit d) (probeUnit ν S f)) a x y| ≤ ε/2 := by
    convert hw using 2
    simp only [link,Ring.spinUnit,grid,adjust,a,Function.comp_apply]
    ring
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd hn).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
