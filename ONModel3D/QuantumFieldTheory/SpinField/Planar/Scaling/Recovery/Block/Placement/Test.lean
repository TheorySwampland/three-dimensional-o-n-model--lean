module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Region

/-! The integer rectangle and its complement eventually contain every lattice
site sampled by a fixed compactly supported test on the corresponding side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}

theorem mem_physical {b : Spacing} {d : Site × Site} {x : Site} :
    x ∈ rect d ↔ ∀ j, location b d.1 j ≤ location b x j ∧ location b x j ≤ location b d.2 j := by
  rw [mem_rect]
  simp only [location,mul_le_mul_iff_right₀ b.property,Int.cast_le]

theorem inner
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) :
    Contains (inside u v) a (fun i => ↑(rect (e i))) := by
  intro f hf
  filter_upwards [stable inside_open hu hv hf.1 hf.2] with i hi x hx
  exact (mem_physical (b := a i)).mpr fun j => ⟨(hi hx j).1.le,(hi hx j).2.le⟩

theorem outer
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) :
    Contains (outside u v) a (fun i => (↑(rect (e i)) : Set Site)ᶜ) := by
  intro f hf
  filter_upwards [stable outside_open hu hv hf.1 hf.2] with i hi x hx hx'
  obtain ⟨j,hj⟩ := hi hx
  have ht := (mem_physical (b := a i)).mp hx' j
  exact hj.elim (not_lt_of_ge ht.1) (not_lt_of_ge ht.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
