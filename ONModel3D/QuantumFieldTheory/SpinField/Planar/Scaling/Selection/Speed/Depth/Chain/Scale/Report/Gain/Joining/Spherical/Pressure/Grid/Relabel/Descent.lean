module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Quotient

/-! Descend an actual bounded operation by testing its charged atoms.
This step uses normal pullbacks on the measured space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Pressure.Convolution (Pulls)
variable {D E : N (Surface.State (Cell n) Unit M n) →L[ℝ] N (Surface.State (Cell n) Unit M n)}

def Descends (D : N W →L[ℝ] N W) : Prop :=
  invisible M n ≤ ((view M n).comp D).ker

theorem descends (hd : Pulls D) (b : Wide)
    (h : ∀ x y : W, Located x → Located y → x.1.seen = y.1.seen →
      inventory x.2.val = inventory y.2.val →
      view M n (D (atom b x)) = view M n (D (atom b y))) :
    Descends D := by
  intro μ hμ
  change view M n (D μ) = 0
  rw [← (view M n).map_zero,view_eq]
  intro T ht
  obtain ⟨S,hS⟩ := hd T
  change ∀ x, N.eval _ (D x) T = N.eval _ x S at hS
  rw [hS,map_zero,_root_.zero_apply]
  refine hμ S (fun x y hx hy hxy he => ?_)
  have hu := view_eq.mp (h x y hx hy hxy he) T ht
  simp only [hS,atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,Surface.charge,
    price he] at hu
  exact mul_left_cancel₀ (Surface.charge_pos b y).ne' hu

def Descends.act (h : Descends D) : Datum M n →L[ℝ] Datum M n :=
  (invisible M n).liftQL ((view M n).comp D) h

theorem Descends.apply (h : Descends D) (x : N W) :
    h.act (view M n x) = view M n (D x) := rfl

theorem Descends.equal (h : Descends D) {x y : N W} (he : view M n x = view M n y) :
    view M n (D x) = view M n (D y) := congrArg h.act he

theorem Descends.comp (h : Descends D) (g : Descends E) : Descends (D.comp E) := by
  intro x hx
  change view M n (D (E x)) = 0
  rw [← h.apply]
  have he : view M n (E x) = 0 := g hx
  rw [he,map_zero]

theorem by_atom {P Q : N W → N W} (hp : Pulls P) (hq : Pulls Q) (b : Wide)
    (h : ∀ w, view M n (P (atom b w)) = view M n (Q (atom b w))) (x : N W) :
    view M n (P x) = view M n (Q x) := by
  refine view_eq.mpr fun T ht => ?_
  exact congrFun (Global.Bound.tested_atom (a := b) (hp T) (hq T)
    (fun w => view_eq.mp (h w) T ht)) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
