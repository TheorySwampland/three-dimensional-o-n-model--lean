module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Arrow

/-! Reflect both patches and the joining site together, preserving separation, inventory and the localized terminal product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

open Pressure.Convolution (inventory_mirror)
open Pressure.Grid.Orbit (mirror_member)

theorem mirror_insert (p : Y) (s : Finset Y) :
    mirror (insert p s) = insert p.mirror (mirror s) := by
  rw [mirror,mirror,image_insert]

theorem mirror_apart {s t : Finset Y} (hs : (Pressure.Geometry.contact n A hA).Apart s t) :
    (Pressure.Geometry.contact n A hA).Apart (mirror s) (mirror t) := by
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  change ¬ dist u.mirror.center v.mirror.center ≤ A/n
  rw [Cell.center_mirror,Cell.center_mirror,Atlas.flip_dist]
  exact hs u hu v hv

theorem reverse_valid {x : V} {s : Finset Y} (hx : M.Valid Cell.center D s x.val) :
    M.Valid Cell.center D (mirror s) (reverse x).val :=
  Reflected.cells hx

theorem reverse_insert {x : V} {p : Y} {s : Finset Y}
    (hx : M.Valid Cell.center D (insert p.mirror (mirror s)) x.val) :
    M.Valid Cell.center D (insert p s) (reverse x).val := by
  rw [← mirror_insert] at hx
  have h := reverse_valid hx
  rwa [mirror_twice] at h

theorem reverse_inventory {x y : V} (he : inventory x.val = inventory y.val) :
    inventory (reverse x).val = inventory (reverse y).val := by
  funext u
  simp only [reverse,inventory_mirror,he]

theorem reverse_union {x y z : V} (he : inventory z.val = inventory x.val + inventory y.val) :
    inventory (reverse z).val = inventory (reverse x).val + inventory (reverse y).val := by
  funext u
  simp only [reverse,inventory_mirror,he,Pi.add_apply]

theorem mirror_scalar (r : ℝ) (x : V) :
    reversal M r (Seed.scalar M r (reverse x).val) = Seed.scalar M r x.val := by
  simp only [Seed.scalar,reversal_project,Reflected.raw,reverse,Graph.mirror_mirror]

theorem mirrored_local (u : Localized hθ hn r A hA R) :
    Localized hθ hn r A hA (mirrored R) where
  permute := by
    intro p i x y he
    rw [output_mirrored,output_mirrored,← reversal_lift,← reversal_lift,
      u.permute p.mirror i _ _ (reverse_inventory he)]
  separate := by
    intro p i x y z S₀ T₀ hx hy ha he
    have h := mirror_apart ha
    rw [mirror_insert] at h
    rw [output_mirrored,output_mirrored,← reversal_lift,← reversal_lift,
      u.separate p.mirror i _ _ _ _ _ (reverse_valid hx) (reverse_valid hy) h (reverse_union he),
      map_mul,mirror_scalar]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
