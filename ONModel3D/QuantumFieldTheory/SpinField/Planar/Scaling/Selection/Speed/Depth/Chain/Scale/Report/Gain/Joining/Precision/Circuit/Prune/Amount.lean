module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Scalar

/-! No extra expense is incurred by padding the unused parent coordinates or summing ordinary retained outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
variable [Fintype C] (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "L₀" => (fun _ : Site => K)
variable (w : Finset Site → ℝ)
    (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)

theorem sum_reduced (x : Words C X₀) :
    (∑ a : Words C M₀, |reduced pad P K hI D₀ x a|) =
      if D₀ ⊆ I then ∑ b : Words C I, |row pad P K x D₀ b| else 0 := by
  by_cases hD : D₀ ⊆ I
  · rw [ite_eq_left hD,← (split hI C).symm.sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    simp only [reduced,padded,hD,true_and,out_part,in_part]
    rw [sum_eq_single (fun _ => pad)]
    · rw [ite_eq_left rfl]
    · exact fun b _ hb => by rw [ite_eq_right hb,abs_zero]
    · exact fun h => (h (mem_univ _)).elim
  simp [reduced,hD]

include hI in
theorem scalar_sum {t : ℝ} (hw : ∀ X, 0 < w X) (ht : 0 ≤ t)
    (hc : ∀ y ∈ A, ∀ z, ∑ a, |(P y z).mass a - (K z).mass a| ≤ t)
    (x : Words C X₀) :
    ∑ a, |scalar v pad P K w J x a| ≤ (∏ X ∈ p.1, w X)⁻¹ * t^(p.1 \ v.val).card := by
  have h₀ := (inv_pos.mpr (prod_pos (s := p.1) (fun X _ => hw X))).le
  simp only [scalar_reduced v hI,abs_mul,abs_of_nonneg h₀,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  rw [sum_reduced]
  split
  · rename_i hD
    simp only [row_kernel]
    have he : (Raise.marked I D₀).card = (p.1 \ v.val).card :=
      (Raise.marked_card hD).trans
        ((Raise.marked_card (mem_options.mp v.property).inside).symm.trans
          (mem_options.mp v.property).card)
    rw [← he]
    refine Arrival.cost (I := ↥I) inferInstance (Raise.marked I D₀)
      (Roster.lawsAt pad P x) (Roster.lawsAt pad L₀ x) (t := t) ?_
    intro i hi
    have hm := (Lift.marked_only (mem_options.mp v.property).2.1).1 (mem_filter.mp hi).2
    exact hc i.val (mem_sdiff.mp hm).1 _
  exact pow_nonneg ht _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
