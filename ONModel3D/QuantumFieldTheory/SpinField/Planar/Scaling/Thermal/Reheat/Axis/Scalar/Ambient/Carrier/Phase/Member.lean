module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Member

/-! Pair thermal phase products with adjoint products at reflected times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

open Equator.Rigid.Special.Axis.Probe (chain increments)
open Equator.Rigid.Special.Axis.Divergence.Slice (phase phase_ae phase_intertwine)
open Equator.Rigid.Special.Axis.Margin.Sequence (Reading)
open Selection.Letter.Packet.Field.Plane (zeroRecord)

variable (r : Represents hS hQ T C Ω B J)

open Equator.Rigid.Special.Axis.Divergence.Slice
  (turn move_mirror phase_norm phase_star)
open Equator.Rigid.Special.Axis.Divergence.Slice (increments_pos)
open Equator.Rigid.Special.Axis.Divergence.Local (products ray)
open scoped ComplexConjugate

variable (hS hQ)

include hS hQ in
theorem turn_preserving (b : ℝ) : MeasurePreserving (turn b) Q.toMeasure Q.toMeasure :=
  (mirror_preserving hS hQ).comp (Surface.stationary hS hQ (Pi.single 0 (2*b)))

include hS hQ in
theorem turn_reading (T : Traces hm) (k : Option Cut) (b s : ℝ) :
    (fun w => (observation T k).value (move (Pi.single 0 s) (turn b w))) =ᵐ[Q.toMeasure]
      fun w => (observation T k).value (move (Pi.single 0 (2*b-s)) w) := by
  cases k with
  | none => exact .rfl
  | some k =>
    let a := k.letter
    have he := (Surface.stationary hS hQ (Pi.single 0 (2*b-s))).quasiMeasurePreserving.ae_eq_comp
      (read_mirror hS hQ T a.color a.level a.point.2)
    filter_upwards [he] with w hw
    rw [turn,move_mirror,move_add,← Pi.single_add,neg_add_eq_sub]
    exact congrArg (NonGaussian.Charge.Truncation.clip k.c) hw

/-- The conjugate functional of the reflected field. -/
def flip (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : Lp ℂ 2 Q.toMeasure :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp
    (Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hS hQ b) X)

theorem flip_ae (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    ⇑(flip hS hQ b X) =ᵐ[Q.toMeasure] fun w => conj (X (turn b w)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hS hQ b) X),
    Lp.coeFn_compMeasurePreserving X (turn_preserving hS hQ b)] with w h₁ h₂
  rw [flip,h₁]
  exact congrArg conj h₂

def pair (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : H × H :=
  (J X,J (flip hS hQ b X))

def pairMap (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (b : ℝ) :
    Lp ℂ 2 Q.toMeasure →L[ℝ] H × H :=
  let A := J.restrictScalars ℝ
  A.prod (A.comp (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 Q.toMeasure).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hS hQ b)).toContinuousLinearMap.restrictScalars ℝ)))

omit [CompleteSpace H] in
theorem pairMap_apply (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    pairMap hS hQ J b X = pair hS hQ J b X := rfl

end

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

open Equator.Rigid.Special.Axis.Probe (chain increments)
open Equator.Rigid.Special.Axis.Divergence.Slice (phase phase_ae phase_intertwine)
open Equator.Rigid.Special.Axis.Margin.Sequence (Reading)
open Selection.Letter.Packet.Field.Plane (zeroRecord)

variable (r : Represents hS hQ T C Ω B J)

open Equator.Rigid.Special.Axis.Divergence.Slice
  (turn move_mirror phase_norm phase_star)
open Equator.Rigid.Special.Axis.Divergence.Slice (increments_pos)
open Equator.Rigid.Special.Axis.Divergence.Local (products ray)
open scoped ComplexConjugate

include r

theorem member {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (hm : StrictMono s) {b : ℝ}
    (hb : ∀ i, s i < 2*b) (U : Fin k → Option Cut) (c : Fin k → ℝ)
    {N : Set (H →L[ℂ] H)}
    (hN : ∀ i q, Divergence.Slice.phase (physical B (U i)) q ∈ N) :
    ∃ Y : Lp ℂ 2 Q.toMeasure, (⇑Y =ᵐ[Q.toMeasure] fun w =>
        ∏ i, Complex.exp (Complex.I * c i * (observation T (U i)).value (move (Pi.single 0 (s i)) w))) ∧
      pair hS hQ J b Y ∈ products C Ω N b := by
  let s' (i : Fin k) := 2*b - s i.rev
  have hs' (i : Fin k) : 0 < s' i := sub_pos.mpr (hb _)
  have hm' : StrictMono s' := fun i l hil => by
    have := hm (Fin.rev_lt_rev.mpr hil)
    unfold s'
    linarith only [this]
  obtain ⟨Y,_,hY,hp⟩ := product r s (increments_pos hs hm) U c
  obtain ⟨Z,_,hZ,hq⟩ := product r s' (increments_pos hs' hm')
    (fun i  => U i.rev) (fun i => -c i.rev)
  refine ⟨Y,hY,k,fun i => Divergence.Slice.phase (physical B (U i)) (c i),s,fun i => ⟨phase_norm (self r (U i)) _,hN i _⟩,
    increments_pos hs hm,increments_pos hs' hm',Prod.ext ?_ ?_⟩
  · exact hp
  · have hf : flip hS hQ b Y = Z := by
      apply Lp.ext
      filter_upwards [flip_ae hS hQ b Y,(turn_preserving hS hQ b).quasiMeasurePreserving.ae_eq_comp hY,
        hZ,ae_all_iff.mpr fun i => turn_reading hS hQ T (U i) b (s i)] with w h₁ h₂ h₃ h₄
      rw [h₁,h₃]
      refine (congrArg conj h₂).trans ?_
      change conj (∏ i, Complex.exp (Complex.I * c i * (observation T (U i)).value (move (Pi.single 0 (s i)) (turn b w)))) = _
      rw [map_prod]
      refine (Equiv.prod_comp Fin.revPerm _).symm.trans (Finset.prod_congr rfl fun i _ => ?_)
      rw [Fin.revPerm_apply,h₄ i.rev,← Complex.exp_conj]
      simp [s']
    change J (flip hS hQ b Y) = _
    rw [hf,hq]
    unfold ray
    congr 1
    funext i
    rw [phase_star (self r (U i.rev))]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase
end
