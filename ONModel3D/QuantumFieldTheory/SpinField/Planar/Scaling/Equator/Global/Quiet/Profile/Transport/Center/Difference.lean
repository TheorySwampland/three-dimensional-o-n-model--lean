module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the numerator and the partition factor as separate readings.
The dependence of the center mask on the test source is included exactly. -/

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

def magneticWeight (F : Frame) (q : ℝ) (f ω : Point 2 → ℝ) :=
  F.correction q 0 ω * f 0

theorem center_insert (F : Frame) (q : ℝ) (f ω : Point 2 → ℝ) :
    F.insert q 0 f ω = F.mask q 0 f F.A - magneticWeight F q f ω • F.point 0 := by
  rw [Frame.insert_mask,shift_zero,Frame.position_zero,magneticWeight]

theorem mean_neg (F : Frame) (f : Point 2 → ℝ) (X : Observable) :
    F.mean f (-X) = -F.mean f X := by
  rw [← neg_one_smul ℝ X,mean_smul,neg_one_mul]

theorem marked_eq (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : Regular B D M f ω) (q : ℝ) (i : Fin 3) :
    marked F q i f ω = Engine.scalarVariation F q f ω i -
      magneticWeight F q f ω * read F f (F.point 0) (F.field (variation F (special i) f ω)) -
      F.one q 0 f ω * scalar F (special i) f ω := by
  let G := variation F (special i) f ω
  let W := magneticWeight F q f ω
  have hc : CompactSource G := hf.variation_compact hν (special i)
  have hv := hc.removed F q 0
  have hw := Frame.covered_weight hρ hf.source.toCompactSource
  have hm := mask_bounded hρ hf.source.toCompactSource q hA
  have hp := point_bounded (F := F) hρ 0
  have hg := Frame.covered_field hρ hc
  have hr := Frame.covered_field hρ hv
  have hb : bulk F q 0 f = F.mask q 0 f F.A := by rw [Frame.bulk_weight,shift_zero]; rfl
  have h₁ : F.mean f (F.insert q 0 f ω * F.field G) =
      F.mean f (F.field G * F.mask q 0 f F.A) - W * read F f (F.point 0) (F.field G) := by
    rw [center_insert,sub_mul,mean_sub (X := F.mask q 0 f F.A * F.field G)
      (Y := (W • F.point 0) * F.field G) hw (hm.mul hg) ((hp.smul _).mul hg),smul_mul_assoc,
      mean_smul,read,mul_comm (F.mask q 0 f F.A),mul_comm (F.point 0)]
  have h₂ : Engine.scalarVariation F q f ω i =
      F.mean f (F.field G * F.mask q 0 f F.A) -
        F.mean f (bulk F q 0 f * F.field (F.removed q 0 G)) := by
    change read F f (F.mask q 0 f F.A) (F.field (F.blank q 0 G)) = _
    rw [Frame.blank,Frame.field_sub hρ hc.integrable hv.integrable,read,sub_mul,
      mean_sub (X := F.field G * F.mask q 0 f F.A)
        (Y := F.field (F.removed q 0 G) * F.mask q 0 f F.A) hw (hg.mul hm) (hr.mul hm),
      hb,mul_comm (F.mask q 0 f F.A)]
  change F.mean f (-(bulk F q 0 f * F.field (F.removed q 0 G))) +
    (F.mean f (F.insert q 0 f ω * F.field G) - F.one q 0 f ω * F.mean f (F.field G)) =
    Engine.scalarVariation F q f ω i - W * read F f (F.point 0) (F.field G) -
      F.one q 0 f ω * F.mean f (F.field G)
  rw [mean_neg,h₁,h₂]
  ring

namespace Engine

def denominator (E : Engine F B) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  read F f 1 (insertionGrid F (special i) E.u f ω (F.extent E.R) (Ward.outer F E.R))

def denominatorCost (E : Engine F B) :=
  finiteCost E.g E.c E.u F.ρ E.r E.d E.L E.K E.J E.A E.H E.e E.D 1 E.R F.t E.p E.C E.T

variable {E : Engine F B}

theorem Valid.denominator (h : Valid E) (hf : Regular B E.D M f ω) (i : Fin 3) :
    |Ward.scalar F (special i) f ω - E.denominator f ω i| ≤ E.denominatorCost := by
  have he := (h.system.whole hf (show Mode (special i) E.D from .inr ⟨i,rfl⟩)
    h.outer h.width).bound
  have hv := h.system.fine.smooth
  have hx : Test F f 1 := ⟨(paid_unit F f E.d).bounded,h.test hf.source⟩
  have h₁ := Frame.covered_field hv (hf.variation_compact E.g.price.free (special i))
  have h₂ : IsBoundedObservable
      (insertionGrid F (special i) E.u f ω (F.extent E.R) (Ward.outer F E.R)) :=
    .finsetSum _ (fun w => (Frame.insert_bounded hv h.system.defect.scalar.bounded
      hf.source.toCompactSource E.u w ω).smul _) _
  rw [hx.sub h₁ h₂,read,mul_one] at he
  exact he

end Engine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
