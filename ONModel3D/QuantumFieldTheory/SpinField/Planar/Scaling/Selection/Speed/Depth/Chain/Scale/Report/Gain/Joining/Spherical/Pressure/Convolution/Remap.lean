module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Mirror
import Mathlib.Tactic.Positivity

/-! Compute the transported state on arbitrary inputs, keeping the support
projection explicit. Reflection and sign commute with repricing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Atlas (Cell)
open Pressure.Geometry (contact)
open Spherical.Projection.Carrier


variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {hb : 0 < b} {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    (hn : 0 < n) (hb' : 4 ≤ b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
open Spherical.Projection
open Spherical.Projection.Reflected (reflect)

theorem reflect_reprice (M : Model F) (hs : 0 < s) (r : ℝ) (x : N Graph) :
    reflect (reprice M hs r x) = reprice M hs r (reflect x) := by
  apply N.ext
  intro T
  exact congrFun (test_raw M s ((pull_reflect.comp (reprice_pull M hs r)) T)
    (((reprice_pull M hs r).comp pull_reflect) T) fun _ => by
      simp only [reprice_raw,Reflected.raw]) x

theorem assign_total (h : Route hb t y) (ht : (contact (n*b) A ha).Connected t)
    (hs : 0 < (σ)) (x : Spherical.Projection.Carrier.Common E) :
    assign h hn hb' ht hA hL S P x = enter S P (place
      (reprice M hs (ρ) (Reflected.project M Cell.center (σ) t (total x)))) := by
  let z := M.restrict Cell.center (σ) t (total x)
  have he := change_price (Model.fit h hn hb' ht hA hL)
    (C := (b:ℝ)^M.exponent * Real.exp (M.toll A*t.card)) (by positivity)
    (Model.charge hn (hb := hb) ht) hs (Carried.forget M _ _ _ z)
  rw [M.recover] at he
  change enter S P (place (M.forget _ _ _ (Model.assign h hn hb' ht hA hL z))) = _
  exact congrArg (fun v => enter S P (place v)) he

theorem bundle_total (hb : 0 < b) (ht : (contact (n*b) A ha).Connected t)
    (hs : 0 < (σ)) (x : N Graph) :
    Model.bundle hn hb' hb ht hA hL x =
      reprice M hs (ρ) (Reflected.project M Cell.center (σ) t x) := by
  let z := M.restrict Cell.center (σ) t x
  have he := bundle_reprice hn hb' hA hL hb ht hs _ (Carried.forget M _ _ _ z)
  rw [Model.bundle,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,M.recover] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
