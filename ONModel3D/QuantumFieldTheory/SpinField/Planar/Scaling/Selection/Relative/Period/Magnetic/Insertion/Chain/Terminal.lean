module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Abel

/-! An insertion at a clear sphere is determined by the ordinary column of the same local domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow

open UniqueCFT.Rigidity.Arc (Jet)
open Letter.Period.Magnetic.Recovery Letter.Period.Magnetic.Recovery.Full
open Finset
open scoped Classical
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ} {η : Wide}
    {n : ℕ} {P : Probes n F q} {R : Family → Jet ℂ n}
    (hc : Chart η P R) (u : Values n (Slot.Mass F q))
local notation "J" => Jet ℂ n

open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Cut)
open Insertion.Tree.Route (sample hit base_printed)
open Insertion.Tree.Route.Remote (left right dropped)
variable [Fintype κ] (b : Book κ) (L H : Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (D₁ : Matrix κ κ (Jet ℂ n)) (hf : Fit F) (he : F.ends = b.ends)
    (hz : b.Printed L D F R) (hu : q < 1/2) (hp : Slot.Placement F (1/3))

open QFTInfra.Foundation (Point)
open Network.Flow.Mark.Tree (plain_clear mem_nodes)
open Network.Flow.Room (Terminal focus)
open Recovery.Local.Word (Reorders)
open Insertion.Tree.Route.Affine (Covariant)

omit [Fintype κ] in
include hf in
theorem free {O : Family} (ho : Book.Remote F O) (hw : Plain O) : Mark.Exterior O := by
  refine ⟨hw,(Mark.plain_interior hf ho.legal hw).2,fun i h => ?_⟩
  have hd := (ho.clear i).resolve_right
    (plain_clear F.protect hw _ (mem_nodes.mpr ⟨i,rfl⟩))
  rw [h,Mobius.Table.radius_zero] at hd
  exact (add_pos zero_lt_one (mul_pos hf.pos ((O.2 i).last_pos F.ratio_ge))).not_ge hd.le

include hc hf he hz hu hp D₁ u

theorem terminal (K : Family → Point 2 → J)
    (hi : ∀ {v w : Family}, Reorders v w → ∀ y, K v y = K w y)
    (hL : Mark.Similar L) (hK : Covariant (pulse K))
    (hv : ∀ O, Mark.Exterior O → Book.Remote F O → Recovery.pair (P O) u = K O 0)
    {a : Family × Sphere} (ha : Terminal F F.bound a) :
    scaled b L D D₁ (pulse K) F a.1 a.2 = Recovery.pair (P (focus a.2 a.1)) u := by
  refine (Insertion.Tree.Route.Affine.focus b D D₁ hL hK hf a.2 a.1).trans
    (witness hc u b L (pulse K 0) D D₁ hf he hz hu hp ?_ ha.clear.remote)
  intro O ho hw
  have he := free hf ho hw
  exact (pulse_word K hi 0 (Mark.plain_interior hf ho.legal hw) he.2.2).trans (hv O he ho).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
