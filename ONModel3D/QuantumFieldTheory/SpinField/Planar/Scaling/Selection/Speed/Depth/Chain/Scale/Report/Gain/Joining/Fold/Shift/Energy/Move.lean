module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Definition

/-! Only the translated central interactions can see a change within the hidden core. -/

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

theorem distant {x y : Word A M} (G : Layers A)
    (h : ∀ i : ↥(box M), i.val ∉ τ v (box (N/2)) → x i = y i)
    (hr : r ∈ radii (4*N)) (hu : u ∉ τ v (box N)) :
    term G r u x = term G r u y := by
  unfold term
  split
  · rename_i e
    apply congrArg (G r)
    funext i
    apply h (atSite e i)
    intro hi
    obtain ⟨z,hz,he⟩ := mem_map.mp hi
    change v+z = u+i.val at he
    have hl : r < 4*N/16+1 := mem_range.mp hr
    apply hu
    have h₁ := add_inside hz (neg_inside i.property) (by omega : N/2+r ≤ N)
    have h₂ := (mem_move v _).mpr h₁
    rwa [← add_assoc,he,add_neg_cancel_right] at h₂
  rfl

theorem reduce {x y : Word A M} (G : Layers A)
    (h : ∀ i : ↥(box M), i.val ∉ τ v (box (N/2)) → x i = y i)
    (hr : r ∈ radii (4*N)) (hv : τ v (box N) ⊆ V) :
    ∑ u ∈ V, (term G r u x-term G r u y) =
      ∑ u ∈ τ v (box N), (term G r u x-term G r u y) :=
  (sum_subset hv (fun _ _ hu => sub_eq_zero.mpr (distant G h hr hu))).symm

theorem local_term (h : τ v (box (4*N)) ⊆ box M) (G : Layers A)
    (hr : r ∈ radii (4*N)) (hu : u ∈ box N) (x : Word A M) :
    term G r (v+u) x = term G r u (crop h x) := by
  have hl : r < 4*N/16+1 := mem_range.mp hr
  have e₀ := move_inside hu (by omega : N+r ≤ 4*N)
  have e₁ : τ (v+u) (box r) ⊆ box M := by
    rw [← Chain.Scale.Report.Gain.Carrier.Balance.move_twice]
    exact (map_subset_map.mpr e₀).trans h
  rw [term,dite_eq_left e₁,term,dite_eq_left e₀]
  apply congrArg (G r)
  funext i
  exact congrArg x (Subtype.ext (add_assoc v u i.val))

theorem crop_difference (h : τ v (box (4*N)) ⊆ box M)
    (hv : τ v (box N) ⊆ sites M) (H : ℕ → Layers A) (x y : Word A M)
    (he : ∀ i : ↥(box M), i.val ∉ τ v (box (N/2)) → x i = y i) :
    short H N M x - core H N (crop h x) = short H N M y - core H N (crop h y) := by
  apply (show ∀ a b c d : Direction, a-c = b-d → a-b = c-d from fun a b c d e => by
    rw [sub_eq_iff_eq_add.mp e]; ring)
  ext i
  cases i with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,map_sub,short,core,zero]
  | succ i =>
    simp only [map_sub,short,core,succ,← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [reduce (H i) he hr hv, StatisticalMechanics.move, sum_map]
    refine sum_congr rfl fun u hu => ?_
    exact congrArg₂ (· - ·) (local_term h _ hr hu x) (local_term h _ hr hu y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
