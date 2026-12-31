module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction

/-! Finite panels determine a controlled functional. Applying a
fixed posterior coefficient preserves this form of control. -/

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

open Letter.Packet (Controlled)
open Meet.Reading (cubes)
open Reference.Action Reference.Action.Series

theorem tested {f g : Module.Dual ℝ (regular v.fixed)}
    (hf : Controlled f) (hg : Controlled g)
    (he : ∀ n y, f (inject v.fixed n y) = g (inject v.fixed n y)) : f = g := by
  apply LinearMap.ext
  intro u
  refine (hf.read_sum u).unique ((hg.read_sum u).congr_fun fun n => ?_)
  have hh : Letter.Packet.piece u n = inject v.fixed n (slice v.fixed n u.val) :=
    Subtype.ext (slice_expand v.fixed n u.val).symm
  rw [hh]
  exact he n _

theorem compose {T : Axis.Kernel v} (ht : Letter.Center.Test.Predicts v.estimates T)
    (h : Axis.Potential v) (h₀ : term 0 h = 0) (d : Unit →₀ ℕ)
    {f : Module.Dual ℝ (regular v.fixed)} (hf : Controlled f) :
    Controlled (Module.Dual.transpose (T (linear (v.U.I v.fixed) h) d) f) := by
  obtain ⟨k,p,hp,C,hC,he⟩ := hf
  have ha := ht (linear (v.U.I v.fixed) h) (by rw [term_linear,h₀,map_zero])
  exact ((Letter.Period.Local.Control.posterior ha d k p hp).smul hC).mono (fun x => he _)

theorem posterior_control {T : Axis.Kernel v} (ht : Letter.Center.Test.Predicts v.estimates T)
    (h : Axis.Potential v) (h₀ : term 0 h = 0)
    (g : Axis.Law v) (hg : ∀ d, Controlled (term d g)) (d : Unit →₀ ℕ) :
    Controlled (term d (Axis.prior v T h g)) := by
  rw [Axis.prior,lift_term]
  let u := fun a : (Unit →₀ ℕ) × (Unit →₀ ℕ) =>
    Module.Dual.transpose (T (linear (v.U.I v.fixed) h) a.1) (term a.2 g)
  have hu : Letter.Period.Local.Control.Bound (fun x => ∑ a ∈ antidiagonal d, ‖u a x‖) :=
    Letter.Period.Local.Control.Bound.sum (u := fun a x => ‖u a x‖)
      fun a _ => compose ht h h₀ a.1 (hg a.2)
  exact hu.mono fun x => by rw [LinearMap.sum_apply]; exact norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
