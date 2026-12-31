module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Series

/-! The full backward functional is controlled, and the constant
terms satisfy the unperturbed stationary identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Update.Power (Pair extract)
open Meet.Restart.Layer (average)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {T : Axis.Kernel v}
    {w : Data v D x U}

open Letter.Packet (Controlled)
open Reference.Action Reference.Action.Series

namespace Profile

variable (z : Profile w)

theorem law_control (j : ℤ) (d : Unit →₀ ℕ) : Controlled (term d (z.G j)) := by
  by_cases hd : d = 0
  · rw [hd,initial]
    exact Letter.Period.Local.Control.mean _
  obtain ⟨n,rfl⟩ := positive hd
  rw [g_coeff]
  obtain ⟨a,k,hk,h⟩ := z.price n
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  exact ⟨a,k,hk,_,(mul_pos hC (show 0 < Axis.growth 1 j from Real.exp_pos _)).le,
    fun f => (Real.norm_eq_abs _).trans_le (hb j f)⟩

theorem prior_control (ht : Letter.Center.Test.Predicts v.estimates T) (j : ℤ)
    (d : Unit →₀ ℕ) : Controlled (term d (Axis.prior v T (z.H j) (z.G (j+1)))) :=
  posterior_control ht (z.H j) (z.origin j) (z.G (j+1)) (z.law_control _) d

theorem initial_forward (T : Axis.Kernel v) (j : ℤ) :
    term 0 (z.H (j+1)) = term 0 (Axis.advance v T (z.H j)) := by
  rw [origin,Axis.advance,Letter.Center.Test.motion,term_linear,lift_initial,term_linear,
    origin,map_zero,map_zero,map_zero]

theorem initial_backward (ht : Letter.Center.Test.Predicts v.estimates T) (j : ℤ) :
    term 0 (z.G j) = term 0 (Axis.prior v T (z.H j) (z.G (j+1))) := by
  have ha := ht (linear (v.U.I v.fixed) (z.H j)) (by rw [term_linear,origin,map_zero])
  rw [initial,Axis.prior,lift_initial,initial,ha.start]
  exact LinearMap.ext fun f => (Meet.Reading.Orbit.mean v.fixed f.val).symm

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
