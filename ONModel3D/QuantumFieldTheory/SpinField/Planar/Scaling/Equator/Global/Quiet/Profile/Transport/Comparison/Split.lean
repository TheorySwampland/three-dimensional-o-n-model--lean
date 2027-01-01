module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Comparison.Gates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The far scalar numerator matches the connected pair exactly. Only the
change of the point mask still has to be paid in the far integral. -/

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

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

variable {E : Engine F B} {y₀ : ℝ}
    {W₁ W₂ V₁ V₂ : Site → ℝ}

theorem quadrature_add (F : Frame) (R : ℝ) (i : Fin 3) (W₁ W₂ V : Site → ℝ) :
    quadrature F R i (W₁+W₂) V = quadrature F R i W₁ V + quadrature F R i W₂ V := by
  simp only [quadrature,Frame.ringMoment,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem quadrature_sub (F : Frame) (R : ℝ) (i : Fin 3) (W₁ W₂ V : Site → ℝ) :
    quadrature F R i (W₁-W₂) V = quadrature F R i W₁ V - quadrature F R i W₂ V := by
  simp only [quadrature,Frame.ringMoment,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

def pointError (F : Frame) (v u : ℝ) (f ω : Point 2 → ℝ) (z : Site) :=
  read F f (F.point 0 - F.mask v 0 f (F.point 0)) (F.insert u z f ω)

theorem point_far (hρ : 0 < F.ρ) (hf : CompactSource f) (ha : IsBoundedObservable F.A)
    (hv : 0 < v) (hu : 0 < u) (hz : 4*v+4*u ≤ ‖F.position z‖) (ω : Point 2 → ℝ) :
    sliceRead F u f ω (F.point 0) z - partialRead F v u f ω (F.point 0) z =
      pointError F v u f ω z := by
  have hi := Frame.insert_bounded hρ ha hf u z ω
  have hp := point_bounded (F := F) hρ 0
  rw [partial_far hv hu hz,sliceRead,pointError,read,read,read,mul_sub,
    mean_sub (X := F.insert u z f ω * F.point 0)
      (Y := F.insert u z f ω * F.mask v 0 f (F.point 0))
      (Frame.covered_weight hρ hf) (hi.mul hp) (hi.mul (mask_bounded hρ hf v hp))]

theorem far_eq (hρ : 0 < F.ρ) (hf : CompactSource f) (ha : IsBoundedObservable F.A)
    (hq : 0 < q) (hv : 0 < v) (hu : 0 < u) (hvq : v ≤ q)
    (hr : 4*q+4*u ≤ r) (hR : 0 < R) (ω : Point 2 → ℝ) (i : Fin 3) :
    let W := bandGate F R r
    let c := magneticWeight F q f ω
    quadrature F R i W (partialRead F q u f ω F.A) -
      c * quadrature F R i W (partialRead F v u f ω (F.point 0)) -
      F.one q 0 f ω * quadrature F R i W (oneRead F u f ω) =
      F.moment q u r R f ω i + c * quadrature F R i W (pointError F v u f ω) := by
  intro W c
  rw [moment_eq]
  simp only [quadrature,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : bandGate F R r z = 0
  · simp [W,Frame.ringMoment,hz]
  have hs := (band_support (by linarith only [hr,hq,hu] : 0 < r) hR hz).1
  have hh := point_far hρ hf ha hv hu (by linarith only [hvq,hr,hs] :
    4*v+4*u ≤ ‖F.position z‖) ω
  rw [product_far hρ hf ha,partial_far hq hu (hr.trans hs.le),← hh]
  unfold c W
  ring

def nearRemainder (E : Engine F B) (q v r : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  let W := bandGate F r E.b
  let c := magneticWeight F q f ω
  quadrature F E.R i W (partialRead F q E.u f ω F.A) -
    c * quadrature F E.R i W (partialRead F v E.u f ω (F.point 0)) -
    F.one q 0 f ω * quadrature F E.R i (outer F r) (oneRead F E.u f ω) +
    c * quadrature F E.R i (bandGate F E.R r) (pointError F v E.u f ω)

theorem Engine.Valid.split (h : E.Valid) (hf : PositiveSource f B)
    (hv : 0 < v) (hvq : v ≤ q) (hr : 4*q+4*E.u ≤ r) (hb : 4*E.b ≤ r) (hR : 4*r ≤ E.R)
    (ω : Point 2 → ℝ) (i : Fin 3) :
    E.model q v f ω i - 2*F.moment q E.u r E.R f ω i = 2*nearRemainder E q v r f ω i := by
  have ha := h.system.defect.scalar.bounded
  have hp := point_bounded (F := F) h.fine.smooth 0
  have he := far_eq h.fine.smooth hf.toCompactSource ha (hv.trans_le hvq) hv h.active.1 hvq hr
    (h.center.1.trans_le h.center.2) ω i
  rw [band_eq F (by linarith only [hb,h.center.1] : 0 < r) hR] at he
  rw [Engine.model,h.partial hf ha,h.partial hf hp,h.full hf,near_plus_far F h.center.1 hb hR,
    quadrature_add,quadrature_add]
  unfold nearRemainder
  rw [band_eq F (by linarith only [hb,h.center.1] : 0 < r) hR]
  simp only [quadrature_sub] at he ⊢
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
