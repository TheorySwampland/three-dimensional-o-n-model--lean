module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Physical

/-! A prescribed open region may demand a tighter rectangle for its
pulse than the one initially chosen for a given magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Equator.Loop.Time.Light.Plane (rectangle)
open Equator.Rigid.Special.Axis.Probe (Letter average average_move average_mem average_self)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)

structure Location (G : Ground H) (C : ℂ → H →L[ℂ] H) (B : Cut → H →L[ℂ] H) : Prop where
  shift : ∃ U : Translation H, U.Covariant G.net.alg ∧ ∀ s : ℝ, U.op (ofSpaceTime s 0 0) = C s
  disk : ∀ (b : Cut) (y : ℂ) (r : ℝ), 0 < r → rectangle b.d b.e ⊆ Metric.ball y r →
    B b ∈ planeNet G.net (Metric.ball y r)

variable {G : Ground H} {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) (a : Location G C B)

include hS hQ h a

theorem local_pulse {O : Set UniqueCFT.Geometry.Wedge.Point} {b : Letter} (hb : b.LocalIn O)
    {c : ℝ} (hc : 0 < c) :
    ∃ D ∈ G.net.alg O, IsSelfAdjoint D ∧ ∀ x : cyclic C Ω B,
      D x.val = (h.restrict.pulse b hc x).val := by
  obtain ⟨U,hU,ht⟩ := a.shift
  obtain ⟨d,e,y,R,hR,hinside,hrect,hdev⟩ := hb
  let k : Cut := ⟨b,c,hc,d,e,Transfer.chartInside b.level b.point.2 d e hinside⟩
  have hlocal := a.disk k y R hR hrect
  rw [planeNet_open _ Metric.isOpen_ball] at hlocal
  have hregion (s : ℝ) (hs : s ∈ tsupport b.temporal) :
      C (s:ℂ) * B k * C (-(s:ℂ)) ∈ G.net.alg O := by
    have hm' := (hU (ofSpaceTime s 0 0) O (B k)).mp ((G.net.mono (hdev s hs)) hlocal)
    have hneg : -ofSpaceTime s 0 0 = ofSpaceTime (-s) 0 0 := by simp [ofSpaceTime]
    rw [Translation.act,ht s,hneg,ht (-s),Complex.ofReal_neg] at hm'
    exact hm'
  refine ⟨average h.clock b.temporal_smooth.continuous b.temporal_compact (B k),
    average_mem h.clock _ _ _ hregion,average_self h.clock _ _ (h.self k),?_⟩
  intro x
  have ha (v : cyclic C Ω B) : (sharp C Ω B (cut b hc) v).val = B k v.val := by
    rw [Wick.sharp_eq hS hQ h (b := cut b hc) (b' := k) rfl rfl,h.sharp_val]
  exact (average_move h.clock_restrict b.temporal_smooth.continuous b.temporal_compact h.clock
    (sharp C Ω B (cut b hc)) (B k) (cyclic C Ω B).subtypeₗᵢ
    (fun s x' => h.time_val (w := (s:ℂ)) (by simp) x') ha x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
