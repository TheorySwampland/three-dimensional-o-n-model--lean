module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Descent

/-! The unaltered operation on normal labelled measures descends
to permutation classes at every used step of the derivative history. -/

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
open Global.Seed (Program)

theorem atom_eq (b : Wide) {x y : W} (hx : Located x) (hy : Located y)
    (he : x.1.seen = y.1.seen) (hi : inventory x.2.val = inventory y.2.val) :
    view M n (atom b x) = view M n (atom b y) := by
  refine view_eq.mpr fun T ht => ?_
  simp only [atom,map_smul,_root_.smul_apply,N.eval_dirac,ht x y hx hy he hi,
    Surface.charge,price hi]

variable {A : ℝ} {L : Cell n → Global.Kernel (Cell n) Unit M n}
    (h : Global.Bound a θ (Fintype.card (Cell n)) B (Global.menu L))
    (d : Program a θ B L r A) {m k : ℕ}

local notation "O" => h.operation m

theorem pulls_relax (k : ℕ) : Pulls ((O).relax k) := by
  intro T
  simp only [Global.Bound.operation,Global.pass,N.eval_push]
  exact ⟨_,fun _ => rfl⟩

theorem pulls_insert (hk : k < m) (i : ℕ) : Pulls ((O).insert k i) := by
  intro T
  simp only [Global.Bound.operation,dite_eq_left (hk.trans_le (le_max_left ..)),Channel.push_eval]
  exact ⟨_,fun _ => rfl⟩

theorem move_atom (hk : k < m) (i : ℕ) (w : W) :
    (O).insert k i (atom (h.level m k) w) = ∑ p, row L p (h.level m (k+1)) i w := by
  rw [h.insert_atom hk,Global.menu,Finset.smul_sum]
  rfl

theorem descend_relax (hk : k < m) : Descends ((O).relax k) := by
  refine descends (pulls_relax h k) (h.level m k) fun x y hx hy he hi => ?_
  rw [h.relax_atom hk,h.relax_atom hk]
  exact atom_eq _ hx hy he hi

include d in
theorem descend_insert (hk : k < m) (i : ℕ) : Descends ((O).insert k i) := by
  refine descends (pulls_insert h hk i) (h.level m k) fun x y hx hy he hi => ?_
  rw [move_atom h hk,move_atom h hk,map_sum,map_sum]
  exact sum_congr rfl fun p _ => same_row d (width_lower ..) (width_upper ..)
    p i hx hy he hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
