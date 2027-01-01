module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Total
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete integration by parts gives the scalar insertion, the primitive
divergence and the two gate surfaces, with their physical volume factors. -/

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

def scalarGrid (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (n : ℕ) (χ : Site → ℝ) :=
  ∑ w ∈ box n, (gateWeight F χ w * a.weight (F.position w)) • coveredSite F u f F.A w

def vectorGrid (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (n : ℕ) (χ : Site → ℝ) :=
  ∑ j, ∑ w ∈ box n, (gateWeight F χ w * speedAt F a j w) • coveredSite F u f (F.defect j) w

def boundary (F : Frame) (a : Velocity) (n : ℕ) (χ : Site → ℝ) (U : Raw) :=
  Count.traction (spacing F.t) n (gateWeight F χ) (speedAt F a)
    (Count.corrected (spacing F.t) U F.A)

theorem sum_trace (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (n : ℕ)
    (χ : Site → ℝ) (ht : ∀ σ, (U σ).trace = 0) (hs : ∀ σ, (U σ).IsSymm)
    (σ : SpinConfiguration 2) :
    let m := atMask F u f σ
    let W := gateWeight F χ
    ∑ j, ∑ i, pair n (fun w => W w * (m w * diff (spacing F.t) i (speedAt F a j) w))
        (tensorAt F U i j) σ = scalarGrid F a u f n χ σ := by
  intro m W
  simp only [pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,scalarGrid]
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he := congrFun (congrArg (translateMark w) (contract F a ht hs w)) σ
  simp only [shift_sum,shift_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [coveredSite,Frame.mask,Pi.mul_apply]
  calc
    _ = W w * (m w * ∑ j, ∑ i, diff (spacing F.t) i (speedAt F a j) w *
        translateMark w (tensorAt F U i j) σ) := by simp only [Finset.mul_sum,mul_assoc]
    _ = _ := by rw [he]; unfold m W atMask; ring

theorem sum_vector (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (n : ℕ)
    (χ : Site → ℝ) (hV : F.V = vector (spacing F.t) U) (σ : SpinConfiguration 2) :
    let m := atMask F u f σ
    let W := gateWeight F χ
    ∑ j, ∑ i, pair n (fun w => W w * ((m*speedAt F a j) w))
        (grad (spacing F.t).val⁻¹ (tensorAt F U i j) i) σ = vectorGrid F a u f n χ σ := by
  dsimp only
  simp only [sum_gradient F a u f n χ hV]
  simp only [vectorGrid,pair,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.mul_apply,coveredSite,Frame.mask,atMask]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
  ring

theorem grid_balance (h : Gate F f u (box n) χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hV : F.V = vector (spacing F.t) U) (ht : ∀ σ, (U σ).trace = 0)
    (hs : ∀ σ, (U σ).IsSymm) (a : Velocity) :
    sheetGrid F a u f (box n) χ U = boundary F a n χ U +
      scalarGrid F a u f n χ + vectorGrid F a u f n χ := by
  funext σ
  have he (i j : Fin 3) := sum_cell h hu hl a i j (tensorAt F U i j) σ
  have hd := congrArg (fun t : Fin 3 → Fin 3 → ℝ => ∑ j, ∑ i, t i j)
    (funext fun i => funext fun j => he i j)
  simp only [Finset.sum_add_distrib] at hd
  rw [sum_trace F a u f n χ ht hs σ,sum_vector F a u f n χ hV σ] at hd
  simp only [sheetGrid,boundary,Count.traction,Pi.add_apply,Finset.sum_apply]
  simpa only [Finset.sum_apply,tensorAt] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
