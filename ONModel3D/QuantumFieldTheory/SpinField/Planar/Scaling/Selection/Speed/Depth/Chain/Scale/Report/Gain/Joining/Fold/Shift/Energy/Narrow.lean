module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Localize

/-! All interactions in the common factor fit within the inner range of the physical barrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy

open Finset PowerSeries WordJet
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
variable {A : Type} {i j k r n N M : ℕ} {u v : Site} {d D c B δ : ℝ}
    {H : ℕ → Layers A} {I : Finset ℕ} {V : Finset Site}

variable {h : τ v (box (4*N)) ⊆ box M}

theorem narrow (hv : ‖v‖ ≤ 1) (H : ℕ → Layers A) :
    Narrow N (near H N ∘ (crop h : Word A M → _)) := by
  intro x y he
  apply congrArg Shield.tilt
  unfold core
  ext i
  cases i with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,zero,coeff_zero_eq_constantCoeff_apply,zero]
  | succ i =>
    rw [succ,succ]
    refine sum_congr rfl fun r hr => sum_congr rfl fun u hu => ?_
    have hr' : r < 4*N/16+1 := mem_range.mp hr
    have hb := move_inside hu (by omega : N+r ≤ 4*N)
    rw [term,dite_eq_left hb,term,dite_eq_left hb]
    apply congrArg (H i r)
    funext z
    exact he (atSite h (atSite hb z))
      (add_inside (unit_site hv) (add_inside hu z.property le_rfl) (by omega))

open Word.Survey (innerSheet)

theorem product_narrow (hv : ‖v‖ ≤ 1) (H : ℕ → Layers A)
    (f : Word A (2*N) → ℝ) :
    Narrow N (fun x : Word A M => near H N (crop h x) * C (f (innerSheet N (crop h x)))) := by
  intro x y he
  have h₁ : near H N (crop h x) = near H N (crop h y) := narrow (h := h) hv H x y he
  have h₂ : innerSheet N (crop h x) = innerSheet N (crop h y) := by
    funext i
    exact he (atSite h ⟨i.val,box_subset (by omega : 2*N ≤ 4*N) i.property⟩)
      (add_inside (unit_site hv) i.property (by omega))
  dsimp only
  rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
