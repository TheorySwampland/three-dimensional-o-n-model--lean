module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Cutoff

/-! When the physical transfer only changes the price, its graph measure
is exactly the repriced input. No approximation by discrete measures is used. -/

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

variable {I J : Type} {u : I → Atlas.Space} {q : J → Atlas.Space}
    {S : Finset I} {T : Finset J} {P : Graph → Prop} {v : N Graph} {r : ℝ}

theorem Carried.reprice (hv : Carried P v) (M : Model F) (hs : 0 < s) (r : ℝ) :
    Carried P (Convolution.reprice M hs r v) := by
  refine hv.push M s (reprice_pull M hs r) fun g hg => ?_
  rw [reprice_raw]
  exact Carried.raw M r hg

theorem reprice_twice (M : Model F) (hs : 0 < s) (hr : 0 < r) (t : ℝ)
    (x : N Graph) :
    reprice M hr t (reprice M hs r x) = reprice M hs t x := by
  apply N.ext
  intro T
  exact congrFun (test_raw M s (((reprice_pull M hr t).comp (reprice_pull M hs r)) T)
    (reprice_pull M hs t T) (fun g => by simp only [reprice_raw])) x

theorem reprice_self (M : Model F) (hs : 0 < s) (x : N Graph) :
    reprice M hs s x = x := by
  apply N.ext
  intro T
  exact congrFun (test_raw M s (reprice_pull M hs s T) (identity T)
    (fun g => by rw [reprice_raw])) x

variable {C : ℝ}
    (h : ∀ x : M.Label u s S, M.Valid q r T x.val)
    (hc : 0 ≤ C) (hp : ∀ x : M.Label u s S, M.price r x.val ≤ C*M.price s x.val)

theorem pull_transfer : Pulls (Model.transfer h hc hp) := by
  unfold Model.transfer
  apply pull_push

theorem change_price (hs : 0 < s) (hv : Carried (M.Valid u s S) v) :
    M.forget q r T (Model.transfer h hc hp (M.restrict u s S v)) = reprice M hs r v := by
  refine hv.equal M s ((pull_forget M q r T).comp
    ((pull_transfer h hc hp).comp (pull_restrict M u s S))) (reprice_pull M hs r) ?_
  intro g hg
  let x : M.Label u s S := ⟨g,hg⟩
  rw [M.restrict_raw u s S x,Model.transfer_atom,M.forget_atom,reprice_raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
