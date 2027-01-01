module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Assign

/-! First assembly preserves the full graph measure up to its change of
price. Empty scalar labels are allowed to have overlapping budget supports. -/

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
set_option maxHeartbeats 440000

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {hb : 0 < b} {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    (hn : 0 < n) (hb' : 4 ≤ b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
theorem assign_reprice (h : Route hb t y) (ht : (contact (n*b) A ha).Connected t)
    (hs : 0 < (σ)) (x : Spherical.Projection.Carrier.Common E) (hx : Carried (M.Valid Cell.center (σ) t) (total x)) :
    total (assign h hn hb' ht hA hL S P x) = reprice M hs (ρ) (total x) := by
  rw [assign,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,extract,
    ContinuousLinearMap.comp_apply,packet_read]
  unfold Model.assign
  exact change_price _ _ _ hs hx

theorem bundle_reprice (hb : 0 < b) (ht : (contact (n*b) A ha).Connected t)
    (hs : 0 < (σ)) (x : N Graph) (hx : Carried (M.Valid Cell.center (σ) t) x) :
    Model.bundle hn hb' hb ht hA hL x = reprice M hs (ρ) x := by
  rw [Model.bundle,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  unfold Model.assign
  exact change_price _ _ _ hs hx

variable {J : Type} [Fintype J] [Nonempty J]
    {I V : J → Finset (Cell (n*b))}

theorem assembly_reprice (hb : 0 < b) (ht : ∀ j, (contact (n*b) A ha).Connected (I j))
    (hs : 0 < (σ)) (x : J → Spherical.Projection.Carrier.Common E) (hx : ∀ j, Carried (M.Valid Cell.center (σ) (V j)) (total (x j)))
    (hi : ∀ j, V j ⊆ I j) (hv : M.Apart Cell.center (σ) V)
    (hy : ∀ j, (I j).image (Cell.parent hb) ⊆ y) :
    total (assemble hn hb' hb ht hA hL S P y x) =
      M.collect (ρ) J (fun j => reprice M hs (ρ) (total (x j))) := by
  have h (j : J) : Model.bundle hn hb' hb (ht j) hA hL (total (x j)) =
      reprice M hs (ρ) (total (x j)) :=
    bundle_reprice hn hb' hA hL hb (ht j) hs _
      ((hx j).mono fun _ hg => Cost.enlarged hg (hi j))
  have h' : Carried (M.Valid Cell.center (ρ) y)
      (M.collect (ρ) J fun j => reprice M hs (ρ) (total (x j))) :=
    Carried.collect M (ρ) (fun j => (hx j).reprice M hs (ρ))
      (Model.gather_valid hn hb' hb hA hL hv
        (fun j => (image_mono (Cell.parent hb) (hi j)).trans (hy j)))
  change total (packet M Cell.center (ρ) y S P
    (M.restrict Cell.center (ρ) y (M.collect (ρ) J
      (fun j => Model.bundle hn hb' hb (ht j) hA hL (total (x j)))))) = _
  rw [packet_read,funext h]
  exact h'.fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
