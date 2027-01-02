module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing

/-! The original registration at lattice spacing r and the measured chart differ by one common dilation. -/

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

theorem slot_at {i : Fin Y.card} :
    (D).families w ((box M).equivFin (index hY i)) =
      place 0 b ((L).family x i) := by
  rw [Scaling.Selection.Letter.Period.Magnetic.Placement.Layout.families,
    Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,put_index,
    Support.Layout.family,Precision.Chart.Child.place_comp]
  have hb : b * (⟨1,one_pos⟩ : Critical.Spacing) = b := by
    apply Subtype.ext
    exact mul_one _
  change place (Scaling.Selection.Letter.Period.Magnetic.Report.center
    (Precision.Visit.parent hV ((box M).equivFin (index hY i)))) b (x i).val =
      place ((b).val • (r₀ • embed (Y.equivFin.symm i).val)) (b * ⟨1,one_pos⟩) (x i).val
  rw [smul_smul,Precision.Visit.dilation_mul,hb]
  change place ((Recovery.Letter.Bump.mesh n).val •
    embed ((box M).equivFin.symm ((box M).equivFin (index hY i))).val) b (x i).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
