module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface

/-! The lattice interchange of spatial axes acts on the full spacetime net. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap

open Equator.Loop.Time
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (time position)
open Lower.Surface (slice sectionAt field stage conjugate_field_le field_le stage_le)
open Lower.Symmetry.Flip (swap)
open Set

noncomputable def exchange (p : Point) : Point :=
  slice (time p) (swap.plane (position p))

theorem exchange_apply (p : Point) :
    exchange p = (p.2.1 - (p.2.2 - p.1) / 2, (p.1 + p.2.2) / 2,
      p.2.1 + (p.2.2 - p.1) / 2) := rfl

theorem exchange_slice (s : ℝ) (z : ℂ) :
    exchange (slice s z) = slice s (swap.plane z) := by
  have ht : time (slice s z) = s := by simp [slice, time, ofSpaceTime]
  have hp : position (slice s z) = z := by
    apply Complex.ext <;> simp [slice, position, ofSpaceTime]
  rw [exchange, ht, hp]

theorem exchange_twice (p : Point) : exchange (exchange p) = p := by
  rw [show exchange p = slice (time p) (swap.plane (position p)) from rfl,
    exchange_slice, Lower.Symmetry.Flip.plane_twice, Lower.Surface.slice_eq]

theorem isOpen_exchange {U : Set Point} (hu : IsOpen U) : IsOpen (exchange '' U) := by
  have hcont : Continuous exchange := by
    rw [funext exchange_apply]
    fun_prop
  have hinv : Function.Involutive exchange := exchange_twice
  rw [hinv.image_eq_preimage_symm]
  exact hu.preimage hcont

private theorem exchange_section (s : ℝ) (U : Set Point) :
    sectionAt s (exchange '' U) = swap.plane '' sectionAt s U := by
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨swap.plane z, ?_, Lower.Symmetry.Flip.plane_twice swap z⟩
    change slice s (swap.plane z) ∈ U
    rw [← exchange_slice, ← he, exchange_twice]
    exact hp
  · rintro ⟨y, hy, rfl⟩
    exact ⟨slice s y, hy, exchange_slice s y⟩

open Filter MeasureTheory Collision NonGaussian
open Light.Plane (localNet nested_le)
open Recovery.Plane.Cone.Physical (translation translation_time)

variable {ν : State} {U₀ : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t U₀ atTop}

local notation "T" => translation hν hW ht
local notation "M" => localNet hν (nested_le U₀ hW) ht
local notation "B" => swap.shift hν hW ht

private theorem stage_image (s : ℝ) (U : Set Point) :
    conjugate B (stage T M s (sectionAt s U)) =
      stage T M s (sectionAt s (exchange '' U)) := by
  let V := UniqueCFT.Modular.Table.translation T (slice s 0)
  have hc : B * V = V * B := by
    ext x
    change B ((T).op (slice s 0) x) = (T).op (slice s 0) (B x)
    rw [translation_time]
    exact DFunLike.congr_fun (swap.shift_time hν hW ht (z := (s : ℂ)) (by simp)).eq x
  change conjugate B (conjugate V (M (sectionAt s U))) =
    conjugate V (M (sectionAt s (exchange '' U)))
  rw [← conjugate_mul, hc, conjugate_mul, swap.image hν hW ht, exchange_section]

theorem image (g : Trace.Grid hν hW ht) (U : Set Point) (hu : IsOpen U) :
    conjugate B (g.surface.net.alg U) = g.surface.net.alg (exchange '' U) := by
  change conjugate B (field T M (interior U)) = field T M (interior (exchange '' U))
  rw [hu.interior_eq, (isOpen_exchange hu).interior_eq]
  refine le_antisymm (conjugate_field_le.mpr ?_) (field_le.mpr ?_)
  · intro s
    rw [stage_image s U]
    exact stage_le T M s _
  · intro s
    rw [← stage_image s U]
    exact conjugate_mono _ (stage_le T M s U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap
end
