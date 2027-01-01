module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exchange the compact source integral with the absolute site sum.
For each fixed tensor site the visible cell weight has finite
support, so even a signed tilted reading can be integrated. -/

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

theorem row_compact (h : Regular B D M f ω) (hu : 0 < u)
    (hl : 128 ≤ u*exp F.t) (a : Velocity) (i j : Fin 3) (w : Site) :
    CompactSource (fieldWeight F a u f i j w) := by
  let s := (Count.annulus (core F u)).image (w-·)
  have hi := cell_change F s (fun z => rowWeight F a u i j z w) (by
    intro z hz
    exact rowWeight_support hu hl fun he =>
      hz (Finset.mem_image.mpr ⟨w-z,he,sub_sub_cancel ..⟩))
  have hf := h.smooth.continuous
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous hf
  exact ⟨hi.1.bdd_mul hf.aestronglyMeasurable (.of_forall hC),h.compact.mul_right⟩

theorem covered_bounded (h : Regular B D M f ω) (hρ : 0 < F.ρ) (u : ℝ)
    (hy : IsBoundedObservable Y) (w : Site) :
    IsBoundedObservable (coveredSite F u f Y w) := by
  have hf := h.source.toCompactSource.removed F u w
  exact (hy.translate w).mul (Frame.covered_weight hρ
    (f := -F.removed u w f) ⟨hf.integrable.neg,hf.compact.neg⟩)

theorem Integral.smul (h : Integral F f X S Y) (b : ℝ) :
    Integral F f X (fun x => b • S x) (b • Y) := by
  refine ⟨fun x => (h.point x).smul _,h.whole.smul _,?_,?_⟩
  · simp only [read_smul]
    exact h.integrable.const_mul b
  simp only [read_smul,integral_const_mul,h.eq]

def rowIntegral (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (i j : Fin 3) (I : Finset Site) (χ : Site → ℝ) (Y : Observable) :=
  ∑ w ∈ I, χ w • (coveredSite F u f Y w * F.field (fieldWeight F a u f i j w))

theorem integrate_layer (h : Regular B D M f ω) (hX : Test F f X)
    (hρ : 0 < F.ρ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hg : Gate F f u I χ) (a : Velocity) (i j : Fin 3) (hy : IsBoundedObservable Y) :
    Integral F f X
      (fun x => let z := siteAt F x
        f x • Mask.openedLayer F u z f (x-F.position z) Y
          (Count.commutator (spacing F.t) i (F.clip u) (a.field F (F.position z) j)))
      (rowIntegral F a u f i j I χ Y) := by
  have he := Integral.sum hX I fun w =>
    (hX.field hρ (row_compact h hu hl a i j w) (covered_bounded h hρ u hy w)).smul (χ w)
  simp_rw [fun x => weighted_layer hg hu hl a i j x Y] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
