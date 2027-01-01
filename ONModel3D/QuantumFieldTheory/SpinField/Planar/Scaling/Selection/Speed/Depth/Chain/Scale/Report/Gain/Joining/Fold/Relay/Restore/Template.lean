module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Definition
import Mathlib.Tactic.Ring

/-! Expand the true inner and outer fields as the same signed sums of ordinary spin products indexed by the menu supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1700000

open Critical Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Recovery.Letter (Sensor)
open QFTInfra.Foundation (Point radius)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open TreeJet.Replace (Frame localize)
open Layout (Readout level wall array batch mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L : ℕ} {p : Site} {R ρ τ r s : Spacing} {ε D η : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "l" => Layout.diameter ρ (Flow.Mark.Book.unit b) v * width L

open Stress.Fixed.Construction.ContactGrid (spinWord)
open Equator.Rigid (axialUnit)
open Network.Eliminate

theorem template_eq (hν : IsFreeBoundaryState betaChi ν) (τ s : Spacing)
    (w : Word) (x : Fin w.length → Point 2) (σ : Ω) :
    template hν τ s w x σ = Short.rate hν τ s ^ w.length *
      spinWord (axialUnit hν) s w.label (points s x) σ := by
  let G (k) := (axialUnit hν s).val * (σ (points s x k)).val (w.label k)
  have he (k : Fin w.length) :
      localize (points s x) (source hν τ s w) k σ = Short.rate hν τ s * G k := by
    simp only [localize,TreeJet.Replace.relocate,source,TreeJet.Thick.origin,Function.comp_apply,
      Pi.smul_apply,smul_eq_mul,Magnet.spinAt,StatisticalMechanics.shift,add_zero,
      Short.rate,G,← mul_assoc,div_mul_cancel₀ _ (axialUnit hν s).property.ne']
  rw [template,Meet.Marker.word]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem inner_eq (hν : IsFreeBoundaryState betaChi ν) {a : ℕ}
    (hc : Cut.Lattice.Covered R b.left a) (z : κ) :
    (Short.inner hν R b.unit b.base b.left a z).val =
      ∑ u : (b.inner z).support, b.inner z u.val •
        template hν b.unit (sampleMesh R a) u.val.val u.val.val.point := by
  funext σ
  rw [Short.inner,Short.input,Sample.inner_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Sample.innerWord_apply hν (hc z u),template_eq,← mul_assoc]
  exact congrArg (· * spinWord (axialUnit hν) (sampleMesh R a) u.val.val.label
    (points (sampleMesh R a) u.val.val.point) σ)
    (Short.coefficient hν b.unit b.base b.left z u.val (sampleMesh R a)).symm

theorem outer_eq (hν : IsFreeBoundaryState betaChi ν) (R : Spacing) (b : Book κ)
    (a : ℕ) (z : κ) :
    (Short.outer hν R b.unit b.base b.right a z).val =
      ∑ u : (b.outer z).support, (b.outer z u.val * (u.val.val.scale b.base)⁻¹) •
        template hν b.unit (sampleMesh R a) u.val.val u.val.val.outer := by
  funext σ
  rw [Short.outer,Short.output,Sample.outer_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Sample.outerWord]
  refine sum_congr rfl fun u _ => ?_
  rw [template_eq,← Short.coefficient hν b.unit b.base b.right z u.val (sampleMesh R a)]
  rw [mul_mul_mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
