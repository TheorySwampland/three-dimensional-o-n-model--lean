module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary

/-! Restriction of a translated mixed word also works when only
a subregion of the new word will be read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

open Critical.Cut (box_subset)
variable {m n N s : ℕ} {v z : Site} {h : move z W ⊆ V}

theorem neg_inside (hv : v ∈ box n) : -v ∈ box n := by
  simpa only [Critical.mem_box_norm,norm_neg] using hv

theorem add_inside (hv : v ∈ box m) (hz : z ∈ box n) (h : m+n ≤ N) : v+z ∈ box N := by
  apply box_subset h
  rw [Critical.mem_box_norm,Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hv) (Critical.mem_box_norm.mp hz))

theorem move_inside (hv : v ∈ box m) (h : m+n ≤ N) : move v (box n) ⊆ box N := by
  intro j hj
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
  exact add_inside hv hz h

theorem move_twice (v z : Site) (W : Finset Site) : move v (move z W) = move (v+z) W := by
  unfold move
  rw [map_map]
  exact congrArg (fun f => W.map f) (Function.Embedding.ext fun x => (add_assoc v z x).symm)

theorem move_back (v : Site) (W : Finset Site) : move (-v) (move v W) = W := by
  rw [move_twice,neg_add_cancel,Tier.move_zero]

theorem move_insert (v z : Site) (W : Finset Site) :
    move v (insert z W) = insert (v+z) (move v W) := by
  rw [move,map_insert]
  rfl

theorem inside_back (h : move v W ⊆ U) : W ⊆ move (-v) U := by
  exact (move_back v W).symm.subset.trans (map_subset_map.mpr h)

theorem Image.subpage {p : Law (↥V → F)} {q : Law (↥W → F)}
    (hp : Image p q (crop h)) (K : F → Law C) (x : ↥V → F × C)
    (hu : U ⊆ W) (S : Finset Site) :
    page K V p x (move z U) (move z S) = page K W q (crop h x) U S := by
  have he : univ.filter (fun i : ↥V => i.val ∈ move z U) =
      (univ.filter (fun i : ↥V => i.val ∈ move z W)).filter (fun i => i.val ∈ move z U) := by
    rw [filter_filter]
    have ht : move z U ⊆ move z W := map_subset_map.mpr hu
    exact filter_congr fun _ _ => ⟨fun hx => ⟨ht hx,hx⟩,And.right⟩
  unfold page restrictedMass
  rw [← hp.mean]
  refine congrArg log (congrArg p.mean (funext fun y => ?_))
  rw [he,prod_filter,prod_crop h,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [atSite,mem_move,Function.comp_apply,crop]
  congr 2

def Consistent (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) : Prop :=
  ∀ {n N : ℕ} {z : Site} (h : move z (box n) ⊆ box N),
    Image (field ν P (box N)) (field ν P (box n)) (crop h)

theorem Consistent.next (hp : Consistent ν P) (K : F → Law C) : Consistent ν (coarse P K) := by
  intro n N z h
  rw [field_coarse,field_coarse]
  exact (hp h).batch_crop K

open Recovery.Layer.Band.Tree (grouped)
variable [MeasurableSpace F] [MeasurableSingletonClass F]

theorem consistent_group {p : Letters F} {κ δ : ℝ} (h : Reported ν p P κ δ)
    (hh : Homogeneous p) (m : ℕ) : Consistent ν (grouped P m) := by
  intro n N z hc
  rw [← block_field h,← block_field h]
  exact block_crop h.entries_pos hh hc m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
