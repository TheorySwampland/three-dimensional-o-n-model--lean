module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Node

/-! The vacuum projection of the measured product agrees with the selected product on every normal input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)

local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Acceleration.Support.Space F (r₀/2) r₀ {0}
local notation "W₀" => Fiber F (r₀/2) r₀ {0}

variable {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {o : F.Tables}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Acceleration.Support.Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}
    (ho : Joining.Precision.Probe.Direct θ hA o ℓ hs M O)

open Scaling.Selection.Letter.Period.Magnetic.Placement (place stack)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (stack_mem)
open Mark.Tree (nodes mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable (hY : Y ⊆ box M) (hV : box M ⊆ box n)
    (hd : (Recovery.Letter.Bump.mesh n).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh n).val = F.period^p)
    (hu : (Slot.scale F ℓ).val/2 ≤ u)
    (x : Fin Y.card → Acceleration.Support.Fiber F ((Slot.scale F ℓ).val/2)
      (Slot.scale F ℓ).val {0})

local notation "L" => Start.layout F (Subtype.property (Slot.scale F ℓ)) hu (Equiv.symm (Finset.equivFin Y))
local notation "D" => Precision.Visit.chartLayout ℓ hV hd hp (Precision.Visit.border hV)
local notation "w" => slot ∘ put (X := box M) Y (unit F (r₀/2) r₀ {0}) x ∘ Equiv.symm (Finset.equivFin (box M))
local notation "b" => Precision.Visit.dilation F ℓ n

local notation "V₀" => Flow.value F.cost F.period_pos o θ.width
variable (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F
    (Flow.value F.cost F.period_pos o θ.width))

include ho hi hY in
theorem point_value :
    O (put Y (point θ (unit F (r₀/2) r₀ {0})) (fun i => point θ (x i))) =
      V₀ ((L).assemble x).val := by
  obtain ⟨n,hV,hd,hp,_,hx⟩ := ho.point
  rw [put_point,hx]
  let A₀ := (L).assemble x
  let B₀ := (Precision.Visit.chartLayout ℓ hV hd hp (Precision.Visit.border hV)).assemble w
  refine Eq.symm (hi (0,Precision.Visit.dilation F ℓ n) A₀.val B₀.val
    ⟨A₀.property.1,A₀.property.2.1⟩ ⟨B₀.property.1,B₀.property.2.1⟩ ?_)
  exact (Scaling.Selection.Letter.Period.Magnetic.Initial.Place.nodes
    (0,Precision.Visit.dilation F ℓ n) A₀.val).symm.trans
      (nodes_eq hY hV hd hp hu x).symm

include ho hi hY in
theorem measured (T : Table.Map (Fiber F u r₀ Y))
    (hT : ∀ z, Slot.price F θ.val z.val * T z = V₀ z.val)
    (y : Fin Y.card → E₀) :
    N.eval _ ((L).product θ hA hs y) T =
      O (put Y (point θ (unit F (r₀/2) r₀ {0})) y) := by
  refine congrFun (Regular.ext θ (layout_regular θ L hA hs T) (padded ho hY) ?_) y
  intro z
  rw [point_value ho hY hu z hi,Support.Layout.product_point,
    Support.point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
  exact hT _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
