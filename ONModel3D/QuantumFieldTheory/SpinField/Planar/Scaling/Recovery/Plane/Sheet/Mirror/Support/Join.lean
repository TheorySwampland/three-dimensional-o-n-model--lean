module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask

/-! Joining two separated gates acts on the two cylinder rows and
multiplies their masked weights. These weights retain a bounded
time layer and any spatial half-space that contains the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open StatisticalMechanics CenterPlane MeasureTheory
open Stiffness.Markov (upper lower)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config area in_area area_plane hit sideFactor)
open UniqueCFT.Entropy (split cylinder_split_symm)

variable {s t : Finset Bit} {x y : Row s} {a b : Row t}

theorem far_bits (hs : Disjoint (neighborhood (area s)) (area t)) : Disjoint s t :=
  Finset.disjoint_left.mpr fun i hi ht => Finset.disjoint_left.mp hs
    (subset_neighborhood _ (in_area (⟨i,hi⟩ : ↥s))) (in_area (⟨i,ht⟩ : ↥t))

private theorem hit_join (hd : Disjoint s t) (x : Row s) (a : Row t) :
    hit ((split hd rfl).symm (x,a)) = hit x ∩ hit a := by
  simp only [hit,cylinder_split_symm,Set.preimage_inter]

private theorem turn_join (hs : Disjoint (neighborhood (area s)) (area t))
    (B : Gate x y) (C : Gate a b) (σ : Config) :
    turn (area (s ∪ t)) (fun u => if u ∈ area s then B.rot u else C.rot u) σ =
      C.change (B.change σ) := by
  have harea : area (s ∪ t) = area s ∪ area t := Finset.image_union s t
  funext u
  rw [harea]
  by_cases hu : u ∈ area s
  · have hv : u ∉ area t := fun hv =>
      Finset.disjoint_left.mp hs (subset_neighborhood _ hu) hv
    simp [Gate.change,turn,hu,hv]
  · by_cases hv : u ∈ area t <;> simp [Gate.change,turn,hu,hv]

set_option maxHeartbeats 800000 in
def joinGate (hs : Disjoint (neighborhood (area s)) (area t))
    (B : Gate x y) (C : Gate a b) :
    Gate ((split (far_bits hs) rfl).symm (x,a)) ((split (far_bits hs) rfl).symm (y,b)) where
  rot := fun u => if u ∈ area s then B.rot u else C.rot u
  sends := by
    intro q hsq w σ
    have hd := far_bits hs
    have hsq' : Disjoint s q := hsq.mono_left Finset.subset_union_left
    have htq' : Disjoint t q := hsq.mono_left Finset.subset_union_right
    have hB := B.sends (Finset.disjoint_union_right.mpr ⟨hd,hsq'⟩)
      ((split htq' rfl).symm (a,w)) σ
    have hC := C.sends (Finset.disjoint_union_right.mpr ⟨hd.symm,htq'⟩)
      ((split hsq' rfl).symm (y,w)) (B.change σ)
    change B.change σ ∈ hit y ∩ hit ((split htq' rfl).symm (a,w)) ↔ _ at hB
    change C.change (B.change σ) ∈ hit b ∩ hit ((split hsq' rfl).symm (y,w)) ↔ _ at hC
    rw [turn_join hs B C]
    simp only [hit_join,Set.mem_inter_iff] at hB hC ⊢
    tauto

theorem value_joinGate (hs : Disjoint (neighborhood (area s)) (area t))
    (B : Gate x y) (C : Gate a b) (σ : Config) :
    Block.value (joinGate hs B C) σ = Block.value B σ * Block.value C σ := by
  have hf : (joinGate hs B C).factor (reflection 0 0 σ) =
      B.factor (reflection 0 0 σ) * C.factor (reflection 0 0 σ) :=
    side_factor_union s t B.rot C.rot hs (reflection 0 0 σ)
  rw [Block.value,Block.value,Block.value,hit_join]
  by_cases hx : σ ∈ hit x <;> by_cases ha : σ ∈ hit a
  · rw [Set.indicator_of_mem (show σ ∈ hit x ∩ hit a from ⟨hx,ha⟩),
      Set.indicator_of_mem hx,Set.indicator_of_mem ha,hf,Complex.ofReal_mul]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => ha he.2),
      Set.indicator_of_notMem ha,mul_zero]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => hx he.1),
      Set.indicator_of_notMem hx,zero_mul]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => hx he.1),
      Set.indicator_of_notMem hx,zero_mul]

private theorem value_measurable_of_depends (B : Gate x y) {U : Set Site}
    (hf : DependsOn (fun σ => sideFactor s B.rot (reflection 0 0 σ)) U)
    (hx : DependsOn ((hit x).indicator (fun _ => (1:ℝ))) U) :
    Measurable[observed 2 U] (Block.value B) := by
  refine measurable_observed ((Block.value_measurable B).mono (observed_le 2 _) le_rfl) ?_
  intro σ τ h
  have he (ξ : Config) : Block.value B ξ = Complex.ofReal ((hit x).indicator (fun _ => (1:ℝ)) ξ) *
      (B.factor (reflection 0 0 ξ) : ℂ) := by
    by_cases hi : ξ ∈ hit x <;> simp [Block.value,hi]
  have hfactor : B.factor (reflection 0 0 σ) = B.factor (reflection 0 0 τ) := hf h
  rw [he,he,hx h,hfactor]

theorem value_time (B : Gate x y) :
    Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] (Block.value B) := by
  apply value_measurable_of_depends B
  · have hsub : ((neighborhood (area s) : Set Site) ∩ upper 0 0) ⊆ upper 0 0 ∩ lower 0 1 :=
      fun _ hu => ⟨hu.2,(abs_le.mp (time_le_one hu.1)).2⟩
    exact (reflected_factor s B.rot).mono hsub
  · refine (hit_indicator s x).mono fun u hu => ?_
    have h : u 0 = 0 := area_plane s hu
    exact ⟨h.ge,h.le.trans (by decide)⟩

theorem value_side (B : Gate x y) (side : Bool) (j : Fin 3) (m : ℤ)
    (h : ∀ u ∈ area s, if side then m+1 ≤ u j else u j ≤ m-1) :
    Measurable[observed 2 (half side j m)] (Block.value B) := by
  cases side
  · have hr := read_lower s B.rot x j m h
    exact value_measurable_of_depends B hr.2.1 hr.2.2
  · have hr := read_upper s B.rot x j m h
    exact value_measurable_of_depends B hr.2.1 hr.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
