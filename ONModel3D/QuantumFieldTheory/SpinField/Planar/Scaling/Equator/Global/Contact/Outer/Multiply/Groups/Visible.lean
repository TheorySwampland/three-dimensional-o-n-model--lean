module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Recovery
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Geometry
import Mathlib.Tactic.Linarith

/-! Every interior rectangle record is strongly recoverable from the
actual time-zero lattice sites in its open window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Metric Set
open Recovery.Cell (information_le information_eq)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (compact_rectangle planePosition visible visible_of_events close_events
  event reached visible_reached)
open Recovery.Plane.Contact.Interior (Expands approximate center_subset)
open Recovery.Plane.Footprint (ambient planeLift)
open Recovery.Plane.Hole.Seam (inner)
open Recovery.Plane.Local (rectangle)
open Recovery.Plane.Transport (pulled_le record embed)
open Recovery.Strong.Magnetic (info_le)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Boundary (germ germ_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

private theorem rectangle_margin {U : Set ℂ} (hU : IsOpen U) {u v : ℂ}
    (hre : u.re ≤ v.re) (him : u.im ≤ v.im) (hsub : rectangle u v ⊆ U) :
    ∃ d > 0, inner u v d ⊆ U := by
  obtain ⟨s,hs,hsU⟩ := (compact_rectangle u v).exists_cthickening_subset_open hU hsub
  let d := s/4
  have hd : 0 < d := div_pos hs (by norm_num)
  refine ⟨d,hd,fun w hw => ?_⟩
  change ((u.re + -(2*d) ≤ w.re ∧ w.re ≤ v.re + 2*d) ∧
    (u.im + -(2*d) ≤ w.im ∧ w.im ≤ v.im + 2*d)) at hw
  obtain ⟨y,hy,hy'⟩ := Recovery.Plane.Contact.Interior.clamp hre (mul_nonneg zero_le_two hd.le)
    (by linarith only [hw.1.1]) hw.1.2
  obtain ⟨z,hz,hz'⟩ := Recovery.Plane.Contact.Interior.clamp him (mul_nonneg zero_le_two hd.le)
    (by linarith only [hw.2.1]) hw.2.2
  let c : ℂ := ⟨y,z⟩
  have hc : c ∈ rectangle u v := ⟨hy,hz⟩
  apply hsU (mem_cthickening_of_dist_le w c s (rectangle u v) hc ?_)
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  change |w.re-y| + |w.im-z| ≤ s
  exact (add_le_add hy' hz').trans (by dsimp [d]; linarith)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => field F z (a n)))

/-- All rectangles inside the window give visible completed germ events. -/
theorem rectangleRecord_visible (h : Expands R) {U : Set ℂ} (hU : IsOpen U) :
    rectangleRecord μ U ≤ visible R.field (fun n =>
      pulled_le (R.mesh n) (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))) := by
  let hD (n : ℕ) := pulled_le (R.mesh n)
    (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))
  refine iSup_le fun u => iSup_le fun v => iSup_le fun ⟨hre,him,hsub⟩ => ?_
  apply close_events
  let L := germ (planeLift '' rectangle u v)
  let _ : MeasurableSpace (Field 2) := ambient
  have hL : L ≤ ambient := (germ_le zero_lt_one).trans (info_le _)
  refine visible_of_events R.field hD hL fun s hs => ?_
  let x := event μ.toMeasure (hL s hs)
  have hx : x ∈ lpMeas ℝ ℝ L 2 μ.toMeasure := mem_lpMeas_indicatorConstLp hL hs _
  have hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1 := by
    filter_upwards [show ⇑x =ᵐ[μ.toMeasure] s.indicator (fun _ => (1 : ℝ))
      from indicatorConstLp_coeFn] with ω hω
    rw [hω]
    by_cases hω' : ω ∈ s <;> simp [hω']
  obtain ⟨d,hd,hmargin⟩ := rectangle_margin hU hre him hsub
  apply approximate (fun n => record ρ (hD n)) (embed R.field x)
  intro W hW
  obtain ⟨y,hy,ht⟩ := h u v hre him d hd x hx hb W hW
  refine ⟨y,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hy n),ht⟩
  simp only [information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono (center_subset (a n) hmargin)

/-- The full rectangle record admits strong representatives in the exact planar observation. -/
theorem rectangleRecord_reached (h : Expands R) {U : Set ℂ} (hU : IsOpen U) :
    lpMeas ℝ ℝ (rectangleRecord μ U) 2 μ.toMeasure ≤ reached R.field (fun n =>
      pulled_le (R.mesh n) (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))) :=
  (lpMeas_mono _ (rectangleRecord_visible R h hU)).trans (visible_reached _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
