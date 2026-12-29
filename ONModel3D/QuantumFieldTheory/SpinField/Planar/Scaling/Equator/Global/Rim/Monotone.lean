module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information

/-! Monotonicity of the two sweeps and of the straight test inside
its square. The upper buffer excludes the whole enlarged test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

private theorem grow (hs : Submodular S) {P Q T : Set ℂ}
    (hp : Sweep.Window P) (hq : Sweep.Window Q) (ht : Sweep.Window T)
    (hle : P ⊆ Q) (hd : Disjoint Q T) :
    mutualCost S P T ≤ mutualCost S Q T := by
  have hm := mutual_left S hp (hq.sdiff hp) ht
  rw [union_sdiff_cancel hle] at hm
  rw [hm]
  exact le_add_of_nonneg_right (charge_nonneg hs (hq.sdiff hp) ht (hd.mono_left sdiff_subset))

theorem flank_mono (hs : StripEntropy S M) (r q W H : ℝ) :
    Monotone (fun t => flank S r q W t H) := by
  intro u v huv
  apply grow hs.submod (window_wall W u H) (window_wall W v H) (window_far r q)
  · rintro z ⟨hx, hx', hy, ht⟩
    exact ⟨hx, hx', hy, ht.trans_le (mul_le_mul_of_nonneg_right huv hx.le)⟩
  exact disjoint_left.mpr fun _ hx hy => hx.1.not_gt hy.2.1

theorem base_mono (hs : StripEntropy S M) (r t : ℝ) : Monotone (base S r t) := by
  intro u v huv
  apply grow hs.submod (window_bed r t u) (window_bed r t v) (window_deep r)
  · rintro z ⟨hx, hy, ht⟩
    exact ⟨hx, hy, ht.trans_le (add_le_add_left huv _)⟩
  exact disjoint_left.mpr fun _ hx hy => hx.2.1.not_gt hy.2.2

open Flat (bar bottom top window_bar window_top window_bottom)

theorem ordered (hs : StripEntropy S M) (he : ExteriorMonotone S) : Rate.Ordered (G S) := by
  intro r w w' h h' _ _ hww hw _ hhh hh
  have hb : bar w h ⊆ bar w' h' :=
    fun _ hz => ⟨hz.1.trans_le hww,hz.2.1,hz.2.2.trans_le hhh⟩
  have hd (i j : ℝ) : Disjoint (bar i j) (bottom r r) :=
    disjoint_left.mpr fun _ hz hu => hz.2.1.not_gt hu.2
  have hu (i j : ℝ) : Disjoint (bar i j) (top r r \ bar i j) :=
    disjoint_left.mpr fun _ hz hv => hv.2 hz
  have hc : Disjoint (bottom r r) (top r r \ bar w h) :=
    disjoint_left.mpr fun z hz hv => (show 0 ≤ z.im from hv.1.2).not_gt hz.2
  refine Arm.Slot.Step.compare hs.submod he (window_bar ..) (window_bar ..) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (hd w h) (hu w h) hc (hd w' h') (hu w' h') hb ?_
    (Subset.refl _) (fun _ hz => ⟨hz.1, fun h' => hz.2 (hb h')⟩)
  rintro z hz
  by_cases hm : z ∈ bar w h
  · exact Or.inl (Or.inl hm)
  refine Or.inr ⟨⟨⟨hz.1.trans_le hw, ?_⟩,hz.2.1⟩,hm⟩
  rw [abs_of_nonneg hz.2.1]
  exact hz.2.2.trans_le hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
