module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Shorten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The counterterm belongs to the same marked scalar insertion. Its gate
can be restored exactly because its physical source factor is zero elsewhere. -/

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

def insertionGrid (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ)
    (n : ℕ) (χ : Site → ℝ) :=
  ∑ w ∈ box n, (gateWeight F χ w * a.weight (F.position w)) • F.insert u w f ω

theorem contact_insert (h : Gate F f u I χ) (hu : 0 < u) (a : Velocity)
    (ω : Point 2 → ℝ) (w : Site) :
    (gateWeight F χ w * a.weight (F.position w)) •
      ((F.correction u w ω * f (F.position w)) • F.point (F.position w)) =
      ((exp F.t)^3)⁻¹ • counterValue F a u f ω w := by
  by_cases he : f (F.position w) = 0
  · rw [counter_zero F a u ω he,he,mul_zero,zero_smul,smul_zero,smul_zero]
  have hh := h.active _ he w (by rw [dist_self]; positivity)
  rw [gateWeight,hh,one_mul,volumeCell,counterValue,contactFactor,counter,Frame.correction,
    smul_smul,smul_smul]
  congr 1
  ring

theorem scalar_insert (h : Gate F f u (box n) χ) (hu : 0 < u) (a : Velocity) (ω : Point 2 → ℝ) :
    scalarGrid F a u f n χ - charge F a u f ω (box n) = insertionGrid F a u f ω n χ := by
  simp only [scalarGrid,charge,insertionGrid,Frame.insert_mask,smul_sub,contact_insert h hu,
    coveredSite,Finset.sum_sub_distrib]

theorem inserted (h : Gate F f u (box n) χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hV : F.V = vector (spacing F.t) U) (ht : ∀ σ, (U σ).trace = 0)
    (hs : ∀ σ, (U σ).IsSymm) (a : Velocity) (ω : Point 2 → ℝ) :
    sheetGrid F a u f (box n) χ U - charge F a u f ω (box n) =
      insertionGrid F a u f ω n χ + boundary F a n χ U + vectorGrid F a u f n χ := by
  rw [grid_balance h hu hl hV ht hs,← scalar_insert h hu]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
