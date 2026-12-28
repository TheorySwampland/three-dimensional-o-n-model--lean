module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Packet

/-! A common margin for each rigid velocity and its two test windows.
All sufficiently fine cell averages retain the original velocity field and
move only the magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff

open Metric

/-- A margin chosen separately for each fixed detector. -/
structure Buffer (u : Test) where
  radius : ℝ
  pos : 0 < radius
  apart : Disjoint (cthickening radius (tsupport ⇑u.left))
    (cthickening radius (tsupport ⇑u.right))
  inner : ∀ x ∈ cthickening radius (tsupport ⇑u.left), ∀ᶠ y in 𝓝 x, ∀ i,
    velocity u.stream i y = (Pi.single 0 u.speed : Point 2) i
  outer : ∀ x ∈ cthickening radius (tsupport ⇑u.right), ∀ᶠ y in 𝓝 x, ∀ i,
    velocity u.stream i y = 0

theorem exists_buffer (u : Test) : Nonempty (Buffer u) := by
  let U := {x | ∀ i, velocity u.stream i x = (Pi.single 0 u.speed : Point 2) i}
  let V := {x | ∀ i, velocity u.stream i x = 0}
  have hl : tsupport ⇑u.left ⊆ interior U := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (u.inner x hx)
  have hr : tsupport ⇑u.right ⊆ interior V := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (u.outer x hx)
  obtain ⟨a, ha, h₁⟩ := u.compact_left.isCompact.exists_cthickening_subset_open isOpen_interior hl
  obtain ⟨b, hb, h₂⟩ := u.compact_right.isCompact.exists_cthickening_subset_open isOpen_interior hr
  obtain ⟨c, hc, hd⟩ := u.apart.exists_cthickenings u.compact_left (isClosed_tsupport _)
  let δ := min c (min a b)
  have hδ : δ ≤ c := min_le_left _ _
  refine ⟨δ, lt_min hc (lt_min ha hb), hd.mono (cthickening_mono hδ _) (cthickening_mono hδ _),
    fun x hx => ?_, fun x hx => ?_⟩
  · exact mem_interior_iff_mem_nhds.mp (h₁ (cthickening_mono
      ((min_le_right c _).trans (min_le_left a b)) _ hx))
  · exact mem_interior_iff_mem_nhds.mp (h₂ (cthickening_mono
      ((min_le_right c _).trans (min_le_right a b)) _ hx))

namespace Buffer

variable {u : Test} (d : Buffer u)

/-- The cap only affects initial coarse meshes. -/
def scale (r : ℝ) : ℝ := min |r| d.radius

theorem scale_eq {r : ℝ} (hr : 0 ≤ r) (h : r ≤ d.radius) : d.scale r = r := by
  rw [scale, abs_of_nonneg hr, min_eq_left h]

theorem scale_zero : d.scale 0 = 0 := d.scale_eq le_rfl d.pos.le

theorem continuous_scale : Continuous d.scale := continuous_abs.min continuous_const

theorem scale_le (r : ℝ) : |d.scale r| ≤ d.radius := by
  rw [scale, abs_of_nonneg (le_min (abs_nonneg _) d.pos.le)]
  exact min_le_right _ _

theorem probe_support (f : RealTest) (hf : HasCompactSupport ⇑f) (r : ℝ) :
    tsupport ⇑(probe f hf (d.scale r)) ⊆ cthickening d.radius (tsupport ⇑f) :=
  (average_support f _).trans (cthickening_mono (d.scale_le _) _)

def sample (r : ℝ) : Test where
  left := probe u.left u.compact_left (d.scale r)
  right := probe u.right u.compact_right (d.scale r)
  stream := u.stream
  speed := u.speed
  compact_left := average_compact u.compact_left _
  compact_right := average_compact u.compact_right _
  compact_stream := u.compact_stream
  apart := d.apart.mono (d.probe_support ..) (d.probe_support ..)
  inner x hx := d.inner x (d.probe_support _ _ _ hx)
  outer x hx := d.outer x (d.probe_support _ _ _ hx)

theorem sample_zero : d.sample 0 = u := by
  have he (f : RealTest) (hf : HasCompactSupport ⇑f) : probe f hf (d.scale 0) = f := by
    apply SchwartzMap.ext
    intro x
    rw [probe_apply, d.scale_zero, average_zero]
  simp only [sample, he]

theorem sample_window (r : ℝ) (p : Part) : (d.sample r).window p = u.window p := rfl

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
