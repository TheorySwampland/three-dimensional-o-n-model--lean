module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Swap

/-! Read every centered singleton in the original kernel. Its
enumeration average preserves all tested products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone)
open Slot (Mass Room)
open Cluster (child Scheme)
open Support (Space)
open Precision.Raise (word)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Gap.Broad (Buffer)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ γ t : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (i : Grid m) (h : Room F u η γ) (o : F.Tables)
    (b : Buffer F m u (Length.width F δ) t)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO hi

theorem normalized_read (hz : i ∈ zone m t) (W : ↥(zone m t) → Mass F u)
    (M : Space F (r*(1/2+δ)) r {address z i}) :
    b.test i η h.fit.one (probe h o (delayed F (l.index+1) O))
      (update W ⟨i,hz⟩ (normalize l h (Bundle.home (address z i) M))) =
    view h o g.room z O r (assembly g l η z (zone m t) i (W ∘ digit z (zone m t) i) M) := by
  rw [← direct g l z i h o b hO hi hz]
  let e := (zone m t).equivFin.symm
  refine (Gap.Broad.Exchange.same_product h (b.layout i)
    (V := update W ⟨i,hz⟩ (normalize l h (Bundle.home (address z i) M)) ∘ e)
    (W := update W ⟨i,hz⟩ (l.up.move η g.protect (g.room.trans_lt g.small)
      (Bundle.home (address z i) M)) ∘ e) ?_).observed h hi _
    (outside h (l.index+1) hO)
  intro j
  simp only [comp_apply]
  by_cases hj : e j = ⟨i,hz⟩
  · rw [hj,update_self,update_self]
    exact Symmetry.Canonical.same _ _
  rw [update_of_ne hj,update_of_ne hj]
  exact Turn.Same.refl _

variable [Fintype A] (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (a : A) {K : Word A m → Law A} (c : A)

set_option maxHeartbeats 1000000 in
theorem variation (p : Law A) (hc : Central (zone m t) K) :
    (∑ w, Gap.Array.change (zone m t) a
      (b.test i η h.fit.one (probe h o (delayed F (l.index+1) O)))
      U (inputs l h m (marked d p) z i) i w * (K w).mass c) =
    view h o g.room z O r (old g l η z (zone m t) i (marked d p) U a K c) := by
  by_cases hz : i ∈ zone m t
  swap
  · rw [unused z _ i a g l η d U c p hc hz,map_zero]
    simp only [Gap.Array.change,dite_eq_right hz,zero_mul,sum_const_zero]
  rw [old,← Equiv.sum_comp (records z (zone m t) i (packet g z i).1 a hz),map_sum]
  unfold Gap.Array.change
  simp only [dite_eq_left hz]
  rw [Gap.Array.sum_extend]
  refine sum_congr rfl fun w _ => ?_
  let j : ↥(zone m t) := ⟨i,hz⟩
  let V := inputs l h m (marked d p) z i
  have he : (fun k => update (fun _ => U) j V k (w k)) = update (U ∘ w) j (V (w j)) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [map_smul,smul_eq_mul,mul_comm]
  simp only [records,Equiv.coe_fn_mk,read_word,raw_record,Gap.Array.row]
  rw [he]
  exact congrArg (_ * ·) (normalized_read g l z i h o b hO hi hz (U ∘ w)
    (marked d p {address z i} (fun _ => w j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
