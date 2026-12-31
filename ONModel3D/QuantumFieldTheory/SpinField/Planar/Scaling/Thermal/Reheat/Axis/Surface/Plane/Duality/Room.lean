module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Cyclic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Timed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Room
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Room
import Mathlib.Tactic.Linarith

/-! Use timed exterior commutation to move a full ball algebra
inside the prescribed open region. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Metric Set
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open Light.Plane (rectangle compact_rectangle samplePoint nested_le)
open Light.Recover (Localized remote_on)
open Lower.Surface (lower upper square_subset_ball ball_subset_square)

variable {χ : ℕ → Band}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}

private theorem TimedExterior.move_le (h : TimedExterior χ hV ht)
    {A D : Set ℂ} {a b c d : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : A ⊆ rectangle a b) (hD : rectangle c d ⊆ D)
    (hmargin : cthickening δ (rectangle a b) ⊆ rectangle c d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, |u| < ε → ∀ Y ∈ localNet χ hV ht A,
      time χ hV ht (u : ℂ) * Y * time χ hV ht (-(u : ℂ)) ∈ localNet χ hV ht D := by
  let P : Patch := fun i _ => Light.Edge.region t i c d
  have hPfit : ∀ᶠ p in V, P.bits p ⊆ Patch.total p := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    exact .of_forall fun i => (Equator.Plane.Limit.eventually_layer (P i 0)).mono fun _ hn =>
      .of_forall fun _ => Equator.Plane.block_mono le_rfl hn
  have hP : Light.Plane.InRect V t D P :=
    ⟨c,d,hD,.of_forall fun p x hx => (Light.Edge.mem_region t p.1 c d x).mp hx⟩
  have hfar : ∀ᶠ p : Index in V, ∀ y ∈ Light.Recover.outside P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z := .of_forall fun p y hy z hz => by
    by_contra! hg
    exact (Finset.mem_sdiff.mp hy).2 ((Light.Edge.mem_region t p.1 c d y).mpr
      (hmargin (mem_cthickening_of_dist_le _ _ δ _ hz hg.le)))
  obtain ⟨ε,hε,hcomm⟩ := h a b δ hδ
  refine ⟨ε,hε,fun u hu Y hY => ?_⟩
  let e : Motion (Hilbert χ hV ht) := Unitary.linearIsometryEquiv ⟨_,time_unitary χ hV ht u⟩
  have he (Z : Hilbert χ hV ht →L[ℂ] Hilbert χ hV ht) :
      e.conjStarAlgEquiv Z = time χ hV ht (u : ℂ) * Z * time χ hV ht (-(u : ℂ)) := by
    change time χ hV ht (u : ℂ) * Z * star (time χ hV ht (u : ℂ)) = _
    rw [← time_star χ hV ht (show 0 ≤ (u : ℂ).im by simp), Complex.conj_ofReal]
  have hloc : Localized V (realize χ hV ht) P (conjugate e (localNet χ hV ht A)) := by
    intro Z hZ
    rw [realize_observe,conjugate_commutant,mem_conjugate]
    apply (localNet_commutant χ hV ht).mpr
    rintro Q X ⟨a',b',hrect,hQ⟩ hX
    have hc := hcomm u hu
      (hQ.mono fun _ hp x hx => hA (hrect (hp x hx))) hfar X Z hX (remote_on hZ hPfit)
    rw [← he] at hc
    simpa only [StarAlgEquiv.symm_apply_apply] using hc.map e.conjStarAlgEquiv.symm
  have hle := Lower.Contact.localized_le hV hPfit hloc fun X hX => by
    rw [realize_observe]
    exact observe_mem χ hV ht hP hX
  rw [← he]
  exact hle (conjugate_mem e hY)

/-- Every nonempty open window contains a ball whose sufficiently short
real-time translates remain in the window algebra. -/
theorem TimedExterior.room {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (h : TimedExterior χ (nested_le U hW) ht)
    {D : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty) :
    Protect.Room χ hW ht D := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨R,hR,hRD⟩ := Metric.isOpen_iff.mp hd z hz
  set r := R/7 with hrdef
  have hr : 0 < r := by linarith only [hR,hrdef]
  have hinner := square_subset_ball z (show 2*r < 3*r by linarith only [hr])
  have houter := (square_subset_ball z (show 2*(3*r) < R by linarith only [hR,hrdef])).trans hRD
  obtain ⟨δ,hδ,hδ'⟩ := (compact_rectangle (lower z r) (upper z r)).exists_cthickening_subset_open
    isOpen_ball hinner
  obtain ⟨ε,hε,hm⟩ := h.move_le hδ (ball_subset_square z r) houter
    (hδ'.trans (ball_subset_square z (3*r)))
  exact ⟨z,r,ε,hr,hε,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
