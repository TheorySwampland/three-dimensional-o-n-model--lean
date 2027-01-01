module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Read
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The primitive divergence is paid on the smallest aperture before summing.
The velocity bound on the whole outer gate is quadratic in its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Selection.Observation.Estimate.Discrete (diff vector tensor)
open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)
variable {n : ℕ} {σ : SpinConfiguration 2}

open Insertion (Pricing)
variable {P : Pricing F.ν B} {N J : ℝ}

theorem extent_bound (hl : 1 ≤ L*exp F.t) (hz : z ∈ box (F.extent L)) :
    ‖F.position z‖ ≤ 9*L := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*(L*exp F.t) by linarith only [hl])
  rw [Frame.position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
  exact (mem_box_norm.mp hz).trans (by unfold Frame.extent; linarith only [hh,hl])

theorem vector_cost (h : Count.Prepared (exp F.t) u J e F.A F.defect)
    (hr : F.Ready P u) (hf : PositiveSource f B) (ha : Mode a D)
    (hl : 1 ≤ L*exp F.t) (hL : 1 ≤ L) (hd : D ≤ L)
    (ho : Reader F f χ X d N) (hg : Gate F f u (box (F.extent L)) χ)
    (hud : u ≤ d) (j : Fin 3) (w : Site) :
    Bill F f X ((gateWeight F χ w * speedAt F a j w) • coveredSite F u f (F.defect j) w)
      (volumeCell F*(10*(9*L)^2*(N*(P.A*e)))) := by
  have hp := paid_vector h hr hf j w
  refine ⟨hp.bounded.smul _,?_⟩
  have hv : 0 < volumeCell F := by unfold volumeCell; positivity
  have hn := ho.nonneg
  have he := hp.nonneg
  by_cases hz : χ w = 0
  · rw [gateWeight,hz,zero_mul,zero_mul,zero_smul,read_zero,abs_zero]
    exact mul_nonneg hv.le (mul_nonneg (by positivity) (mul_nonneg hn he))
  have hw : w ∈ box (F.extent L) := Classical.byContradiction fun ht => hz (hg.support w ht)
  have hs : |speedAt F a j w| ≤ 10*(9*L)^2 :=
    ha.value (by linarith only [hd,hL]) (by linarith only [hL]) (extent_bound hl hw) j
  have hm := ho.pay w hz (hp.extend (F.region_mono w hud))
  rw [read_smul,gateWeight,abs_mul,abs_mul,abs_mul,abs_of_pos hv,← mul_assoc]
  have hc : |χ w| * volumeCell F ≤ volumeCell F :=
    mul_le_of_le_one_left hv.le (ho.gate w)
  exact mul_le_mul (mul_le_mul hc hs (abs_nonneg _) hv.le) hm (abs_nonneg _) (by positivity)

theorem vector_bound (h : Count.Prepared (exp F.t) u J e F.A F.defect)
    (hr : F.Ready P u) (hf : PositiveSource f B) (ha : Mode a D)
    (hl : 1 ≤ L*exp F.t) (hL : 1 ≤ L) (hd : D ≤ L)
    (ho : Reader F f χ X d N) (hg : Gate F f u (box (F.extent L)) χ)
    (hud : u ≤ d) :
    Bill F f X (vectorGrid F a u f (F.extent L) χ)
      (3*(27*9^3*L^3*(10*(9*L)^2*(N*(P.A*e))))) :=
  Bill.three ho.toTest fun j =>
    Bill.cube ho.toTest hl (fun w => vector_cost h hr hf ha hl hL hd ho hg hud j w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
