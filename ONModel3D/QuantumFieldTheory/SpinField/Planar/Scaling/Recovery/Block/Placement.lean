module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Scale
import Mathlib.Tactic.Linarith

/-! Physical placement of all the lattice observations on either side of
a moving rectangle. The compact sets are chosen before the mesh index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}
variable {n : ℕ → ℕ} {m M : ℕ}

theorem inner_compact (ha : Vanishing a)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hn : Tendsto n atTop atTop)
    (hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i) (hm : 1 ≤ m) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ inside u v ∧
      ∀ᶠ i in atTop, (↑(rect (erode (e i) (n i/m/2))) : Set Site) ⊆ location (a i) ⁻¹' U := by
  obtain ⟨d,hd,hl⟩ := lower ha hn hM hm
  refine ⟨central u v d,isCompact_Icc,central_inside hd,?_⟩
  filter_upwards [hl,close hu hv hd] with i h hi x hx
  have hp : 0 < (a i).val := (a i).property
  have he := (eroded (a i)).mp hx
  change location (a i) x ∈ central u v d
  constructor
  · intro j
    change u j + d/2 ≤ location (a i) x j
    linarith only [h,hp,(abs_lt.mp (hi j).1).1,(he j).1]
  intro j
  change location (a i) x j ≤ v j - d/2
  linarith only [h,hp,(abs_lt.mp (hi j).2).2,(he j).2]

theorem outer_compact (ha : Vanishing a)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hn : Tendsto n atTop atTop)
    (hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i)
    (hM' : ∀ᶠ i in atTop, n i ≤ M * Layer.radius (a i)) (hm : 1 ≤ m) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ outside u v ∧
      ∀ᶠ i in atTop, (↑(rect (inflate (e i) (2*(n i/m))) \
        rect (inflate (e i) (n i/m/2))) : Set Site) ⊆ location (a i) ⁻¹' U := by
  obtain ⟨d,hd,hl⟩ := lower ha hn hM hm
  refine ⟨ring u v d (4*M),ring_compact ..,ring_outside hd,?_⟩
  filter_upwards [hl,upper ha hM' m,close hu hv hd] with i h h' hi x hx
  have hp : 0 < (a i).val := (a i).property
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
  have he := (inflated (a i)).mp h₁
  change location (a i) x ∈ ring u v d (4*M)
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · change u j - d/2 - 4*M ≤ location (a i) x j
    linarith only [h',(abs_lt.mp (hi j).1).1,(he j).1]
  · change location (a i) x j ≤ v j + d/2 + 4*M
    linarith only [h',(abs_lt.mp (hi j).2).2,(he j).2]
  rw [inflated (a i)] at h₂
  obtain ⟨j,hj⟩ := not_forall.mp h₂
  refine ⟨j,?_⟩
  by_cases h₃ : location (a i) x j ≤ u j - d/2
  · exact .inl h₃
  right
  have h₄ : location (a i) (e i).1 j - (a i).val * ↑(n i/m/2) ≤ location (a i) x j := by
    linarith only [h₃,hp,h,(abs_lt.mp (hi j).1).2]
  have h₅ := not_le.mp (fun hy => hj ⟨h₄,hy⟩)
  linarith only [h₅,hp,h,(abs_lt.mp (hi j).2).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
