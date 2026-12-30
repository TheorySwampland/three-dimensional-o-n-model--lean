module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Word

/-! Lift ordered products of sharp magnetic phases through the thermal projection. -/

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

def observation (T : Traces hm) : Option Cut → Reading Q zeroRecord
  | none => Reading.one Q zeroRecord
  | some k => T.observation k.letter k.pos

def physical (B : Cut → H →L[ℂ] H) : Option Cut → H →L[ℂ] H
  | none => 1
  | some k => B k

private theorem one (x : Lp ℂ 2 Q.toMeasure) :
    (Reading.one Q zeroRecord).ambientMul x = x := by
  apply Lp.ext
  filter_upwards [(Reading.one Q zeroRecord).ambientMul_apply x] with w hw
  rw [hw]
  change ((1 : ℝ) : ℂ) * x w = x w
  rw [Complex.ofReal_one,one_mul]

theorem preserves (k : Option Cut) {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ future hS hQ T) :
    (observation T k).ambientMul x ∈ future hS hQ T := by
  cases k with
  | none => rwa [observation,one]
  | some k => exact cut_mem k hx

include r

theorem self (k : Option Cut) : IsSelfAdjoint (physical B k) := by
  cases k with
  | none => exact IsSelfAdjoint.one _
  | some k => exact r.wick.self k

theorem maps (k : Option Cut) {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ future hS hQ T) :
    J ((observation T k).ambientMul x) = physical B k (J x) := by
  cases k with
  | none => rw [observation,one,physical,one_apply_eq_self]
  | some k => exact r.cut_map k hx

theorem lifts {x : Lp ℂ 2 Q.toMeasure} (k : Option Cut) (c : ℝ) (hx : x ∈ future hS hQ T) :
    Divergence.Slice.phase (observation T k).ambientMul c x ∈ future hS hQ T ∧ J (Divergence.Slice.phase (observation T k).ambientMul c x) = Divergence.Slice.phase (physical B k) c (J x) := by
  let S := future hS hQ T
  let : CompleteSpace S := (future_closed hS hQ T).completeSpace_coe
  let i := S.subtypeL
  let A : S →L[ℂ] S := ((observation T k).ambientMul.comp i).codRestrict S fun v => preserves k v.property
  let v : S := ⟨x,hx⟩
  have he : Divergence.Slice.phase (observation T k).ambientMul c x = i (Divergence.Slice.phase A c v) :=
    phase_intertwine i (B := (observation T k).ambientMul) (M := A) (fun _ => rfl) c v
  rw [he]
  exact ⟨(Divergence.Slice.phase A c v).property,(phase_intertwine (J.comp i) (B := physical B k) (M := A)
    (fun u => (maps r k u.property).symm) c v).symm⟩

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

open Equator.Rigid.Special.Axis.Divergence.Slice (depth depth_increments)

section

variable (hS hQ T)

/-- The product of the phases in the field space, one gap after another. -/
private def bulk : (k : ℕ) → (Fin k → ℝ) → (Fin k → Option Cut) → (Fin k → ℝ) → Lp ℂ 2 Q.toMeasure
  | 0, _, _, _ => (vacuum Q).val
  | k+1, d, B, c => forward hS hQ (d 0)
      (Divergence.Slice.phase (observation T (B 0)).ambientMul (c 0) (bulk k (Fin.tail d) (Fin.tail B) (Fin.tail c)))

end

private theorem bulk_ae (k : ℕ) (d : Fin k → ℝ) (B : Fin k → Option Cut) (c : Fin k → ℝ) :
    ⇑(bulk hS hQ T k d B c) =ᵐ[Q.toMeasure] fun w =>
      ∏ i, Complex.exp (Complex.I * c i * (observation T (B i)).value (move (Pi.single 0 (depth k d i)) w)) := by
  induction k with
  | zero =>
    filter_upwards [vacuum_ae Q] with w hw
    rw [Fin.prod_univ_zero]
    exact hw
  | succ k ih =>
    let Y := bulk hS hQ T k (Fin.tail d) (Fin.tail B) (Fin.tail c)
    have hs := (Surface.stationary hS hQ (Pi.single 0 (d 0))).quasiMeasurePreserving
    filter_upwards [forward_ae hS hQ (d 0) (Divergence.Slice.phase (observation T (B 0)).ambientMul (c 0) Y),
      hs.ae_eq_comp (phase_ae (observation T (B 0)).ambientMul_apply (c 0) Y),hs.ae_eq_comp (ih (Fin.tail d) (Fin.tail B) (Fin.tail c))] with w h₁ h₂ h₃
    change forward hS hQ (d 0) (Divergence.Slice.phase (observation T (B 0)).ambientMul (c 0) Y) w = _
    simp only [Function.comp_apply] at h₁ h₂ h₃
    change Y (move (Pi.single 0 (d 0)) w) = _ at h₃
    rw [h₁,h₂,h₃,Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
    rw [move_add,← Pi.single_add,
      show depth k (Fin.tail d) i + d 0 = depth (k+1) d i.succ from add_comm _ _]
    rfl

include r

private theorem realizes (k : ℕ) (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    (U : Fin k → Option Cut) (c : Fin k → ℝ) :
    bulk hS hQ T k d U c ∈ future hS hQ T ∧ J (bulk hS hQ T k d U c) =
      chain C Ω k (fun i => Complex.I * (d i : ℂ)) (fun i => Divergence.Slice.phase (physical B (U i)) (c i)) := by
  induction k with
  | zero => exact ⟨vacuum_mem hS hQ T,r.unit⟩
  | succ k ih =>
    obtain ⟨hm,he⟩ := ih (Fin.tail d) (fun i => hd i.succ) (Fin.tail U) (Fin.tail c)
    obtain ⟨hp,ha⟩ := lifts r (U 0) (c 0) hm
    refine ⟨forward_mem (hd 0).le hp,?_⟩
    rw [bulk,r.forward_map (hd 0).le hp,ha,he,chain,mul_comm Complex.I]
    rfl

theorem product {k : ℕ} (s : Fin k → ℝ) (hs : ∀ i, 0 < increments s i)
    (U : Fin k → Option Cut) (c : Fin k → ℝ) :
    ∃ X : Lp ℂ 2 Q.toMeasure, X ∈ future hS hQ T ∧
      (⇑X =ᵐ[Q.toMeasure] fun w => ∏ i, Complex.exp (Complex.I * c i *
        (observation T (U i)).value (move (Pi.single 0 (s i)) w))) ∧
      J X = chain C Ω k (fun i => Complex.I * ((increments s i : ℝ) : ℂ))
        (fun i => Divergence.Slice.phase (physical B (U i)) (c i)) := by
  have hd := depth_increments k s 0
  simp only [sub_zero] at hd
  obtain ⟨hf,hp⟩ := realizes r k (increments s) hs U c
  refine ⟨_,hf,?_,hp⟩
  have h := bulk_ae (hS := hS) (hQ := hQ) (T := T) k (increments s) U c
  rwa [hd] at h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase
end
