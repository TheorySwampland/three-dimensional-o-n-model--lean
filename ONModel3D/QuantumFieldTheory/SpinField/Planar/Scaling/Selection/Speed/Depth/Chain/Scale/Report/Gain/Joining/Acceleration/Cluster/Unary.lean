module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Grid

/-! Identify the general one-input packet in the parent
coordinates, without choosing identifications of types indexed
by extensionally equal finite supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Register (fine)
open Lag (Cut Collar)
variable {γ : ℝ} {y x : Site} {w : Collar F u r (r*δ/10) a}

def atParent (x : Site) (hy : Y = {x}) : Space F u r Y →L[ℝ] Mass F u := by
  subst Y
  exact Bundle.home x

theorem atParent_term (q : ℝ) (hy : output m D = {y}) (hd : D.card = 1) (z : Input) :
    Bundle.home y (term g η h q hy hd (fun _ => z)) =
      atParent y hy (merge g η h q (fun _ => z.2)) := by
  suffices he : ∀ (Y : Finset Site) (d : ℕ) (hy' : output m D = Y) (hd' : D.card = d)
      (hu : Y = {y}), atParent y hu (term g η h q hy' hd' (fun _ => z)) =
        atParent y hy (merge g η h q (fun _ => z.2)) from he _ 1 hy hd rfl
  intro Y d hy' hd' hu
  subst Y d
  rfl

theorem unary {v : ℝ} {P : Fin d → Finset Site}
    (L : Support.Layout F u v r r P Y) (hv : v ≤ u) (hr : Slot.Room F u η γ)
    (c : Cut F u a) (hd : d = 1) (hy : Y = {y}) (hP : ∀ i, P i = {0})
    (hz : ∀ i, L.center i - r • embed y = c.z) (ht : ∀ i, L.scale i = scale F a)
    (z : Mass F u) (μ : ∀ i, Space F u r (P i))
    (hμ : ∀ i, HEq (μ i) (Support.toSingle r z)) :
    atParent y hy (Bundle.extend F r hv Y
      (L.product η hr.fit.one hr.upper μ)) = c.push hr z := by
  subst d Y
  have he : P = fun _ => {0} := funext hP
  subst P
  have hm : μ = fun _ => Support.toSingle r z := funext fun i => eq_of_heq (hμ i)
  rw [hm]
  exact L.home_product hv hr c (hz 0) (ht 0) z

theorem cast_eval {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = Y) (T : G →L[ℝ] Space F u r X) (z : G) :
    HEq (castMap e T z) (T z) := by subst Y; rfl

theorem isolated_eval (q : ℝ) (z : Pair F u r) (hi : Isolated m H D X) :
    HEq (entry F u r q m H D X z) (Support.toSingle r (z.2 (anchor X))) := by
  rw [entry,dite_eq_left hi]
  exact cast_eval _ _ _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
