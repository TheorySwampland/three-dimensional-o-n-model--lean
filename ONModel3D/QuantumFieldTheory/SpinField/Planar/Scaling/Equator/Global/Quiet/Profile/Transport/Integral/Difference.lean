module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The global discrepancy is an integral of local signed readings.
All three terms are tested against the same mark in the actual
source, with a single normalization. -/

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

def sheet (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (I : Finset Site) (χ : Site → ℝ) (U : Raw) :=
  ∑ j, ∑ i, rowIntegral F a u f i j I χ (Count.corrected (spacing F.t) U F.A i j)

def charge (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ) (I : Finset Site) :=
  ∑ z ∈ I, ((exp F.t)^3)⁻¹ • counterValue F a u f ω z

def localDifference (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ)
    (U : Raw) (x : Point 2) :=
  let z := siteAt F x
  f x • effect F a ω x -
    (f x • Mask.moved F U a u z f (x-F.position z) - counterValue F a u f ω z)

theorem counter_zero (F : Frame) (a : Velocity) (u : ℝ) (ω : Point 2 → ℝ)
    (hz : f (F.position z) = 0) : counterValue F a u f ω z = 0 := by
  simp only [counterValue,contactFactor,hz,zero_mul,mul_zero,zero_smul]

theorem integrate_counter (h : Test F f X) (hρ : 0 < F.ρ) (hu : 0 < u)
    (hg : Gate F f u I χ) (a : Velocity) (ω : Point 2 → ℝ) :
    Integral F f X (fun x => counterValue F a u f ω (siteAt F x)) (charge F a u f ω I) := by
  refine h.cells _ _ (fun z => (point_bounded hρ _).smul _) fun z hz => counter_zero F a u ω ?_
  exact Classical.byContradiction fun hn => hz
    (hg.inside hn (by rw [dist_self]; positivity))

theorem integrate_sheet (h : Regular B D M f ω) (hX : Test F f X)
    (hρ : 0 < F.ρ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t) (hg : Gate F f u I χ)
    (ht : ∀ i j, IsBoundedObservable (Count.corrected (spacing F.t) U F.A i j))
    (a : Velocity) :
    Integral F f X
      (fun x => f x • Mask.moved F U a u (siteAt F x) f (x-F.position (siteAt F x)))
      (sheet F a u f I χ U) := by
  have he := Integral.sum hX Finset.univ fun j => Integral.sum hX Finset.univ
    fun i => integrate_layer h hX hρ hu hl hg a i j (ht i j)
  simp only [Mask.moved,Finset.smul_sum]
  exact he

theorem integrate_difference (h : Regular B D M f ω) (hX : Test F f X)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hu : 0 < u)
    (hl : 128 ≤ u*exp F.t) (hg : Gate F f u I χ)
    (ht : ∀ i j, IsBoundedObservable (Count.corrected (spacing F.t) U F.A i j))
    (a : Velocity) :
    Integral F f X (localDifference F a u f ω U)
      (F.field (variation F a f ω) - (sheet F a u f I χ U - charge F a u f ω I)) :=
  (hX.action h hν hρ a).sub ((integrate_sheet h hX hρ hu hl hg ht a).sub
    (integrate_counter hX hρ hu hg a ω) hX) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
