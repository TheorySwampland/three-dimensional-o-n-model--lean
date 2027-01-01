module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Result
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Assemble the operator pairing from the actual lattice law.
The finite spatial sum acts on the full space of bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

open Source.Gate (width width_pos origin)
open Final.Moment (Suitable depth)
open Leibniz (Controlled Priced)

namespace Tile

theorem length_regular (P : Tile) (hs : 0 < P.s) :
    ContDiff ℝ ∞ (Function.uncurry (fun x => lengthLog P.t P.s (P.source x) P.u)) := by
  have hd : ContDiff ℝ ∞ (fun x => D P.s x) := by
    simp only [Source.Motion.D,Q,quadratic_dot,dotProduct]
    fun_prop
  have hu : ContDiff ℝ ∞ (fun x => U P.s x P.u) := by
    refine hd.div ?_ fun x => (show 0 < 1+P.u^2*Q P.s x from
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (Q_nonneg hs.le _))).ne'
    simp only [Q,quadratic_dot,dotProduct]
    fun_prop
  have hx : ContDiff ℝ ∞ (fun y : Point 2 × Point 2 => P.source y.1) :=
    by unfold source; fun_prop
  have hw : ContDiff ℝ ∞ (fun y : Point 2 × Point 2 =>
      (exp P.t * U P.s (P.source y.1) P.u)⁻¹ • y.2 + P.u • P.source y.1) :=
    (((contDiff_const.mul (hu.comp hx)).inv
      (fun y => (mul_pos (exp_pos _) (U_pos hs.le (P.source y.1) _)).ne')).smul
        contDiff_snd).add (hx.const_smul P.u)
  exact (contDiff_const.add ((hu.comp hx).log fun _ => (U_pos hs.le _ _).ne')).add
    ((hd.comp hw).log fun _ => (D_pos hs.le _).ne')

theorem apply_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Point 2 → X →L[ℝ] ℝ} (h : ContDiff ℝ ∞ R) (g : X) :
    ContDiff ℝ ∞ (fun x => R x g) := (ContinuousLinearMap.apply ℝ ℝ g).contDiff.comp h

theorem fixed_regular (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < P.s) :
    FixedSmooth P F w := by
  intro i g J
  obtain ⟨R,hr,he⟩ := Moment.smooth_read F w hν hρ hA hf (length_regular P hs)
    (J := fun _ => J) (fun _ => contDiff_const) i
  have hh : ContDiff ℝ ∞ (fun x => R x g) :=
    apply_smooth hr g
  simp only [he] at hh
  exact hh

theorem assembly (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < P.s) (hε : 0 < ε)
    (hW : ∀ i, ContDiff ℝ ∞ (P.amplitude W i)) :
    ∃ R, Reader P F w ε W R := by
  choose T hT eT using Moment.smooth_read F w hν hρ hA hf (length_regular P hs)
    (J := fun x z => P.gate F ε z x) (gate_smooth P F hs hε)
  refine ⟨fun i x => P.amplitude W i x • T i x,fun i => Moment.Response.mul_term (V := Moment.Response.Signal) (hW i) (hT i),?_⟩
  intro i x g
  rw [_root_.smul_apply,smul_eq_mul,eT]
  rfl

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
