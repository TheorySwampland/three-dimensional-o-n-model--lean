module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement

/-! A panel in the exterior can be confined to a prescribed
physical neighbourhood on the outside of the limiting rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

def border (u v : Point 2) (δ : ℝ) : Set (Point 2) :=
  outside u v ∩ {x | ∀ j, u j - δ < x j ∧ x j < v j + δ}

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}
    {n : ℕ → ℕ} {m M : ℕ} {δ : ℝ}

theorem border_open (u v : Point 2) (δ : ℝ) : IsOpen (border u v δ) := by
  have h : Continuous (fun x : Point 2 => (x,u,v)) := continuous_id.prodMk continuous_const
  let p : Point 2 × Point 2 := (fun j => u j - δ,fun j => v j + δ)
  have hi : Continuous (fun x : Point 2 => (x,p)) := continuous_id.prodMk continuous_const
  exact (outside_open.preimage h).inter (inside_open.preimage hi)

theorem outer_border
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) (δ : ℝ) :
    Contains (border u v δ) a (fun i => (rect (e i) : Set Site)ᶜ) :=
  fun f h => outer hu hv f ⟨h.1,h.2.trans Set.inter_subset_left⟩

theorem outer_ring (ha : Vanishing a)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hn : Tendsto n atTop atTop)
    (hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i)
    (hM' : ∀ᶠ i in atTop, n i ≤ M * Layer.radius (a i)) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ border u v δ ∧
      ∀ᶠ i in atTop, (↑(rect (inflate (e i) (2*(n i/m))) \
        rect (inflate (e i) (n i/m/2))) : Set Site) ⊆ location (a i) ⁻¹' U := by

  obtain ⟨U,hU,hs,hx⟩ := outer_compact ha hu hv hn hM hM' hm
  let lo : Point 2 := fun j => u j - δ/2
  let hi : Point 2 := fun j => v j + δ/2
  refine ⟨U ∩ Set.Icc lo hi,hU.inter_right isClosed_Icc,?_,?_⟩
  · intro x h
    refine ⟨hs h.1,fun j => ?_⟩
    have hu' : u j - δ/2 ≤ x j := h.2.1 j
    have hv' : x j ≤ v j + δ/2 := h.2.2 j
    constructor <;> linarith only [hu',hv',hδ]
  filter_upwards [hx,hl,close hu hv (half_pos hδ)] with i h h₀ hc x he
  have hh := (inflated (a i)).mp (Finset.mem_sdiff.mp he).1
  have ht : (a i).val * ↑(2*(n i/m)) ≤ δ/8 := by
    have hq := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.div_le_self (n i) m) : ((n i/m:ℕ):ℝ) ≤ ↑(n i)) (a i).property.le
    push_cast
    linarith only [hq,h₀]
  refine ⟨h he,fun j => ?_,fun j => ?_⟩
  · change u j - δ/2 ≤ location (a i) x j
    linarith only [ht,hδ,(hh j).1,(abs_lt.mp (hc j).1).1]
  · change location (a i) x j ≤ v j + δ/2
    linarith only [ht,hδ,(hh j).2,(abs_lt.mp (hc j).2).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
