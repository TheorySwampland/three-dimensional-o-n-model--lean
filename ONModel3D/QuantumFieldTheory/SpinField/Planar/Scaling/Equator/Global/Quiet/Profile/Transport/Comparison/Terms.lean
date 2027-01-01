module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Write the two center numerators, the denominator and the desired pair
moment using a single lattice quadrature. The special weight contributes two. -/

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

def quadrature (F : Frame) (R : ℝ) (i : Fin 3) (W V : Site → ℝ) :=
  ∑ z ∈ box (F.extent R), F.ringMoment W i z * V z

def sliceRead (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) (X : Observable) (z : Site) :=
  read F f X (F.insert u z f ω)

def partialRead (F : Frame) (q u : ℝ) (f ω : Point 2 → ℝ) (X : Observable) (z : Site) :=
  read F f (F.mask q 0 f X) (F.insert u z (F.blank q 0 f) ω)

def oneRead (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) (z : Site) := F.one u z f ω

def bandGate (F : Frame) (a b : ℝ) (z : Site) := outer F a z * (1 - outer F b z)

def productRead (F : Frame) (q u : ℝ) (f ω : Point 2 → ℝ) (z : Site) := F.pair q u z f ω

theorem quadrature_special (hx : Test F f X) (hρ : 0 < F.ρ)
    (ha : IsBoundedObservable F.A) (hg : CompactSource G) (ω : Point 2 → ℝ)
    (i : Fin 3) (R u : ℝ) (χ : Site → ℝ) :
    read F f X (insertionGrid F (special i) u G ω (F.extent R) χ) =
      2 * quadrature F R i χ (fun z => read F f X (F.insert u z G ω)) := by
  rw [insertionGrid,hx.sum _ (fun w => (Frame.insert_bounded hρ ha hg u w ω).smul _),
    quadrature,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [read_smul,gateWeight,volumeCell,special_weight,Frame.ringMoment]
  ring

theorem Engine.Valid.partial (h : E.Valid) (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (q : ℝ) (ω : Point 2 → ℝ) (i : Fin 3) :
    E.centerAt q f ω i X = 2 * quadrature F E.R i (Ward.outer F E.R - Ward.outer F E.b)
      (partialRead F q E.u f ω X) :=
  quadrature_special (test_mask h.fine.smooth hf.toCompactSource q hx) h.fine.smooth
    h.system.defect.scalar.bounded (hf.blank F q 0).toCompactSource ω i E.R E.u _

theorem Engine.Valid.full (h : E.Valid) (hf : PositiveSource f B) (ω : Point 2 → ℝ)
    (i : Fin 3) :
    E.denominator f ω i = 2 * quadrature F E.R i (Ward.outer F E.R) (oneRead F E.u f ω) := by
  have ht : Test F f 1 := ⟨(paid_unit F f E.d).bounded,h.test hf⟩
  rw [Engine.denominator,quadrature_special ht h.fine.smooth h.system.defect.scalar.bounded
    hf.toCompactSource]
  simp only [read,mul_one]
  rfl

theorem moment_eq (F : Frame) (q u a R : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) :
    F.moment q u a R f ω i =
      quadrature F R i (bandGate F R a) (productRead F q u f ω) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Frame.ringMoment,bandGate,outer,outer,productRead]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
