module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Gap

/-! The rounded corners converge to the prescribed corners on
every vanishing mesh. Exact location preimages inherit the same
positive physical gap as the open domains. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

variable {a : ℕ → Spacing} {u v : Point 2} {δ : ℝ} {D E : Set (Point 2)}

theorem converges (ha : Vanishing a) {p : Point 2} {b : ℕ → Site}
    (h : ∀ i j, |location (a i) (b i) j - p j| ≤ (a i).val) :
    Tendsto (fun i => location (a i) (b i)) atTop (𝓝 p) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => by simpa only [Real.dist_eq] using h i j) ha

theorem inside (ha : Vanishing a) (u v : Point 2) :
    ∃ e : ℕ → Site × Site, Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u) ∧
      Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v) ∧
      ∀ i, location (a i) ⁻¹' Placement.inside u v = (rect (e i) : Set Site) :=
  ⟨fun i => opened (a i) u v,converges ha (fun i j => (control (a i) u v j).1),
    converges ha (fun i j => (control (a i) u v j).2.1),fun i => opened_eq (a i) u v⟩

theorem outside (ha : Vanishing a) (u v : Point 2) :
    ∃ e : ℕ → Site × Site, Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u) ∧
      Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v) ∧
      ∀ i, location (a i) ⁻¹' Placement.outside u v = (rect (e i) : Set Site)ᶜ :=
  ⟨fun i => closed (a i) u v,converges ha (fun i j => (control (a i) u v j).2.2.1),
    converges ha (fun i j => (control (a i) u v j).2.2.2),fun i => closed_eq (a i) u v⟩

theorem physical (hg : ∀ x ∈ D, ∀ y ∈ E, δ ≤ dist x y) (b : Spacing) :
    ∀ x ∈ location b ⁻¹' D, ∀ y ∈ location b ⁻¹' E, δ ≤ b.val * ‖x-y‖ := by
  intro x hx y hy
  rw [← distance]
  exact hg _ hx _ hy

theorem physical_inner (ha : Vanishing a) (hw : ∀ j, u j < v j) (hδ : 0 < δ)
    (hg : ∀ x ∈ Placement.inside u v, ∀ y ∈ E, δ ≤ dist x y) :
    Distance.Gap (fun i => location (a i) ⁻¹' Placement.inside u v)
      (fun i => location (a i) ⁻¹' E) := by
  obtain ⟨e,hu,hv,he⟩ := inside ha u v
  simp only [he]
  refine gap_inner ha hw hu hv hδ (.of_forall fun i => ?_)
  rw [← he i]
  exact physical hg (a i)

theorem physical_outer (ha : Vanishing a) (hw : ∀ j, u j < v j) (hδ : 0 < δ)
    (hg : ∀ x ∈ Placement.outside u v, ∀ y ∈ E, δ ≤ dist x y) :
    Distance.Gap (fun i => location (a i) ⁻¹' Placement.outside u v)
      (fun i => location (a i) ⁻¹' E) := by
  obtain ⟨e,hu,hv,he⟩ := outside ha u v
  simp only [he]
  refine gap_outer ha hw hu hv hδ (.of_forall fun i => ?_)
  rw [← he i]
  exact physical hg (a i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
