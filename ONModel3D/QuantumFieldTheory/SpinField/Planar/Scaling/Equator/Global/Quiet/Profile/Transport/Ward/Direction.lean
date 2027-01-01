module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the marked Ward observable with the existing derivative
of the central insertion whenever the variation is represented by
a logarithmic test vanishing at the origin. -/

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

open Rigid.Special.Source.Insertion (driveTest leg one_derivative)

theorem marked_derivative (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    {W b : Point 2 → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    (ho : Continuous ω) (hb : Continuous b) (h₀ : b 0 = 0)
    (hg : variation F (special i) (F.source W ω) ω = driveTest F (F.source W ω) ω b)
    (u : ℝ) :
    HasDerivAt (fun r : ℝ => F.one u 0 (F.source W (ω + r • b)) (ω + r • b))
      (marked F u i (F.source W ω) ω) 0 := by
  refine (one_derivative hν hρ hA hW hK ho hb u 0).congr_deriv ?_
  simp only [marked,hg,leg,Frame.position_zero,h₀,mul_zero,zero_smul,sub_zero]

theorem variation_eq (hν : IsFreeBoundaryState betaChi F.ν)
    {W : Point 2 → ℝ} (hW : DifferentiableAt ℝ W x) (ho : DifferentiableAt ℝ ω x)
    (a : Velocity) :
    variation F a (F.source W ω) ω x =
      Rigid.Special.Source.Insertion.drive F (F.source W ω) ω x *
        (a.weight x - fderiv ℝ ω x (a.value x)) -
      fderiv ℝ W x (a.value x) * gain F.ν F.t (exp (ω x)) := by
  have h₁ := (Rigid.Special.Source.Insertion.gain_hasDerivAt_exp hν F.t (ω x)).comp_hasFDerivAt
    x ho.hasFDerivAt
  have h₂ := hW.hasFDerivAt.mul h₁
  have he : fderiv ℝ (F.source W ω) x = _ := h₂.fderiv
  rw [variation,he]
  simp only [Rigid.Special.Source.Insertion.drive,Frame.source,Function.comp_apply,
    _root_.add_apply,_root_.smul_apply,
    smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
