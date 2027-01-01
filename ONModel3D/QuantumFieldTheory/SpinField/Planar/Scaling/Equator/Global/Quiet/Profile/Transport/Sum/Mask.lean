module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Silent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact product rule. Differencing the masked velocity produces a
commutator with the spatial gate, whose masked factors are all one. -/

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

def gateWeight (F : Frame) (χ : Site → ℝ) (w : Site) := χ w * volumeCell F

def atMask (F : Frame) (u : ℝ) (f : Point 2 → ℝ) (σ : SpinConfiguration 2) (w : Site) :=
  F.weight (-F.removed u w f) σ

theorem mask_cut (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hz : ‖z‖ ≤ 1) (v : Site → ℝ) (w : Site) (σ : SpinConfiguration 2) :
    (gateWeight F χ (w+z)-gateWeight F χ w) * (atMask F u f σ (w+z)*v (w+z)) =
      (gateWeight F χ (w+z)-gateWeight F χ w) * v (w+z) := by
  by_cases he : χ (w+z) = χ w
  · rw [gateWeight,gateWeight,he,sub_self,zero_mul,zero_mul]
  rw [atMask,gate_mask h hu hl hz he,Pi.one_apply,one_mul]

theorem mask_commutator (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (v : Site → ℝ) (w : Site) (i : Fin 3) (σ : SpinConfiguration 2) :
    Count.commutator (spacing F.t) i (gateWeight F χ) (atMask F u f σ * v) w =
      Count.commutator (spacing F.t) i (gateWeight F χ) v w := by
  have hn : ‖-step i‖ ≤ 1 := by rw [norm_neg]; exact step_norm i
  rw [Count.commutator_eq,Count.commutator_eq,sub_eq_add_neg w (step i),
    Pi.mul_apply,Pi.mul_apply,mask_cut h hu hl (step_norm i),mask_cut h hu hl hn]

theorem masked_cell (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (i j : Fin 3) (w : Site) (Y : Observable) (σ : SpinConfiguration 2) :
    cellTerm F a u f i j w Y σ =
      volumeCell F * (atMask F u f σ w * diff (spacing F.t) i (speedAt F a j) w -
        diff (spacing F.t) i (atMask F u f σ * speedAt F a j) w) * translateMark w Y σ := by
  have he : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,exp_neg]
  simp only [cellTerm,adjacent,coveredSite,Frame.mask,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.mul_apply,diff,he,atMask,sub_eq_add_neg w (step i)]
  ring

theorem split_cell (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (a : Velocity) (i j : Fin 3) (w : Site) (Y : Observable) (σ : SpinConfiguration 2) :
    let W := gateWeight F χ
    let m := atMask F u f σ
    let v := speedAt F a j
    (χ w • cellTerm F a u f i j w Y) σ =
      Count.commutator (spacing F.t) i W v w * translateMark w Y σ +
        (W w * (m w * diff (spacing F.t) i v w)) * translateMark w Y σ -
        diff (spacing F.t) i (fun z => W z * ((m*v) z)) w * translateMark w Y σ := by
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,masked_cell,← mask_commutator h hu hl _ _ _ σ,
    Count.commutator]
  unfold gateWeight
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
