module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation by parts with the full masked velocity, evaluated at a fixed
spin configuration. No subtraction of the exterior source is needed. -/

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

theorem Gate.weight (h : Gate F f u I χ) {w : Site} (hw : w ∉ I) : gateWeight F χ w = 0 := by
  rw [gateWeight,h.support w hw,zero_mul]

theorem sum_cell (h : Gate F f u (box n) χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (a : Velocity) (i j : Fin 3) (Y : Observable) (σ : SpinConfiguration 2) :
    let W := gateWeight F χ
    let m := atMask F u f σ
    let v := speedAt F a j
    (∑ w ∈ box n, χ w • cellTerm F a u f i j w Y) σ =
      pair (n+1) (Count.commutator (spacing F.t) i W v) Y σ +
        pair n (fun w => W w * (m w * diff (spacing F.t) i v w)) Y σ +
        pair n (fun w => W w * ((m*v) w)) (grad (spacing F.t).val⁻¹ Y i) σ := by
  intro W m v
  have hc (w : Site) (hw : w ∉ box n) : χ w • cellTerm F a u f i j w Y = 0 := by
    rw [h.support w hw,zero_smul]
  have hm (w : Site) (hw : w ∉ box n) : W w * (m w * diff (spacing F.t) i v w) = 0 := by
    rw [show W w = 0 from h.weight hw,zero_mul]
  have hv (w : Site) (hw : w ∉ box n) : W w * ((m*v) w) = 0 := by
    rw [show W w = 0 from h.weight hw,zero_mul]
  have he := Finset.sum_subset (Critical.Cut.box_subset (Nat.le_succ n))
    (f := fun w => χ w • cellTerm F a u f i j w Y) (fun w _ hw => hc w hw)
  rw [he,Count.pair_gradient _ hv,Count.extend_pair hm (Nat.le_succ n)]
  simp only [pair,Pi.neg_apply,Finset.sum_apply,split_cell h hu hl,
    Pi.smul_apply,smul_eq_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,sub_eq_add_neg]
  rfl

theorem sum_gradient (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (n : ℕ)
    (χ : Site → ℝ) (hV : F.V = vector (spacing F.t) U) (j : Fin 3) (σ : SpinConfiguration 2) :
    let m := atMask F u f σ
    let W := gateWeight F χ
    let v := speedAt F a j
    ∑ i, pair n (fun w => W w * ((m*v) w))
        (grad (spacing F.t).val⁻¹ (tensorAt F U i j) i) σ =
      pair n (fun w => W w * ((m*v) w)) (F.defect j) σ := by
  intro m W v
  have he : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,exp_neg]
  have hd : Count.divergence (spacing F.t).val⁻¹ (Count.corrected (spacing F.t) U F.A) =
      F.defect := by
    rw [Count.corrected_divergence,he,← hV]
    rfl
  rw [← hd,Count.divergence,pair_sum,Finset.sum_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
