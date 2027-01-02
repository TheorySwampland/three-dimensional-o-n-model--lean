module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Inventory

/-! Retain only the actual support and the inventory of a valid
registered atom. These data suffice to test each insertion row. -/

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

def Stable (T : Table.Map W) : Prop :=
  ∀ x y, Located x → Located y → x.1.seen = y.1.seen →
    inventory x.2.val = inventory y.2.val → T x = T y

def On (A : Finset Y) (x : N W) : Prop :=
  ∀ T : Table.Map W, (∀ w, Located w → w.1.seen = A → T w = 0) → N.eval _ x T = 0

theorem On.congr {A : Finset Y} {x : N W} (h : On A x) {T S : Table.Map W}
    (he : ∀ w, Located w → w.1.seen = A → T w = S w) :
    N.eval _ x T = N.eval _ x S := by
  rw [← sub_eq_zero,← map_sub]
  refine h _ fun w hw ha => ?_
  change T w - S w = 0
  exact sub_eq_zero.mpr (he w hw ha)

variable (M)

def pack (A : Finset Y) (g : Graph) : W :=
  (⟨A,fun _ => ()⟩,M.pick Cell.center σ (univ : Finset Y) g)

theorem pack_measurable (A : Finset Y) : Measurable (pack M A) :=
  measurable_const.prodMk (M.measurable_pick _ _ _)

variable {M}

theorem pack_eq (w : W) : pack M w.1.seen w.2.val = w := by
  refine Prod.ext ?_ (M.pick_val _ _ _ w.2)
  rcases w with ⟨⟨A,f⟩,g⟩
  have hf : f = fun _ => () := Subsingleton.elim _ _
  subst f
  rfl

theorem pack_val {A : Finset Y} {g : Graph} (h : M.Valid Cell.center σ A g) :
    (pack M A g).2.val = g := by
  have hg : M.Valid Cell.center σ (univ : Finset Y) g := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i => ?_⟩
    obtain ⟨x,_,hx⟩ := h.2.2.2.2 i
    exact ⟨x,mem_univ _,hx⟩
  exact congrArg Subtype.val (M.pick_val _ _ _ ⟨g,hg⟩)

theorem pack_located {A : Finset Y} {g : Graph} (h : M.Valid Cell.center σ A g) :
    Located (pack M A g) := by
  unfold Located
  rw [pack_val h]
  exact h

theorem Stable.packed {T : Table.Map W} (h : Stable T) (A : Finset Y)
    {g f : Graph} (hg : M.Valid Cell.center σ A g) (he : inventory g = inventory f) :
    T (pack M A g) = T (pack M A f) := by
  have hf := valid he hg
  exact h _ _ (pack_located hg) (pack_located hf) rfl (by rw [pack_val hg,pack_val hf,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
