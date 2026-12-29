module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Timed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Cyclic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Inclusion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith

/-! A uniform time interval for joint exterior commutation gives a protected ball. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter Set Metric MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open Light (Index Patch)
open Light.Plane (time time_unitary time_star observe rectangle mem_rectangle compact_rectangle
  samplePoint localNet nested nested_le Hilbert realize)
open Light.Recover (Localized outside remote_on)
open NonGaussian (betaChi)

private def lower (z : ℂ) (r : ℝ) : ℂ := ⟨z.re-r, z.im-r⟩

private def upper (z : ℂ) (r : ℝ) : ℂ := ⟨z.re+r, z.im+r⟩

private theorem ball_subset_square (z : ℂ) (r : ℝ) :
    ball z r ⊆ rectangle (lower z r) (upper z r) := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have hre := abs_le.mp ((Complex.abs_re_le_norm (x-z)).trans hx.le)
  have him := abs_le.mp ((Complex.abs_im_le_norm (x-z)).trans hx.le)
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  apply mem_rectangle.mpr
  change (z.re-r ≤ x.re ∧ z.im-r ≤ x.im) ∧ (x.re ≤ z.re+r ∧ x.im ≤ z.im+r)
  exact ⟨⟨by linarith only [hre.1], by linarith only [him.1]⟩,
    ⟨by linarith only [hre.2], by linarith only [him.2]⟩⟩

private theorem square_subset_ball (z : ℂ) {r R : ℝ} (h : 2*r < R) :
    rectangle (lower z r) (upper z r) ⊆ ball z R := by
  intro x hx
  have hbox := mem_rectangle.mp hx
  change (z.re-r ≤ x.re ∧ z.im-r ≤ x.im) ∧ (x.re ≤ z.re+r ∧ x.im ≤ z.im+r) at hbox
  have hre : |(x-z).re| ≤ r := by
    rw [Complex.sub_re, abs_le]
    exact ⟨by linarith only [hbox.1.1], by linarith only [hbox.2.1]⟩
  have him : |(x-z).im| ≤ r := by
    rw [Complex.sub_im, abs_le]
    exact ⟨by linarith only [hbox.1.2], by linarith only [hbox.2.2]⟩
  rw [mem_ball, dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_le_add hre him).trans_lt (by linarith only [h]))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hν : IsFreeBoundaryState betaChi ν}
  {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}

private theorem TimedExterior.move_le (h : TimedExterior hν hV ht)
    {A D : Set ℂ} {a b c d : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : A ⊆ rectangle a b) (hD : rectangle c d ⊆ D)
    (hmargin : cthickening δ (rectangle a b) ⊆ rectangle c d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, |u| < ε → ∀ Y ∈ localNet hν hV ht A,
      time hν hV ht (u : ℂ) * Y * time hν hV ht (-(u : ℂ)) ∈ localNet hν hV ht D := by
  let P : Patch := fun i _ => Light.Edge.region t i c d
  have hPfit : ∀ᶠ p in V, P.bits p ⊆ Patch.total p := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    exact .of_forall fun i => (Plane.Limit.eventually_layer (P i 0)).mono fun _ hn =>
      .of_forall fun _ => Plane.block_mono le_rfl hn
  have hP : Light.Plane.InRect V t D P :=
    ⟨c,d,hD,.of_forall fun p x hx => (Light.Edge.mem_region t p.1 c d x).mp hx⟩
  have hfar : ∀ᶠ p : Index in V, ∀ y ∈ outside P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z := .of_forall fun p y hy z hz => by
    by_contra! hg
    exact (Finset.mem_sdiff.mp hy).2 ((Light.Edge.mem_region t p.1 c d y).mpr
      (hmargin (mem_cthickening_of_dist_le _ _ δ _ hz hg.le)))
  obtain ⟨ε,hε,hcomm⟩ := h a b δ hδ
  refine ⟨ε,hε,fun u hu Y hY => ?_⟩
  let e : Motion (Hilbert hν hV ht) := Unitary.linearIsometryEquiv ⟨_,time_unitary hν hV ht u⟩
  have he (Z : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) :
      e.conjStarAlgEquiv Z = time hν hV ht (u : ℂ) * Z * time hν hV ht (-(u : ℂ)) := by
    change time hν hV ht (u : ℂ) * Z * star (time hν hV ht (u : ℂ)) = _
    rw [← time_star hν hV ht (show 0 ≤ (u : ℂ).im by simp), Complex.conj_ofReal]
  have hloc : Localized V (realize hν hV ht) P (conjugate e (localNet hν hV ht A)) := by
    intro Z hZ
    rw [Light.Plane.realize_observe,conjugate_commutant,mem_conjugate]
    apply (Light.Plane.localNet_commutant hν hV ht).mpr
    rintro Q X ⟨a',b',hrect,hQ⟩ hX
    have hc := hcomm u hu
      (hQ.mono fun _ hp x hx => hA (hrect (hp x hx))) hfar X Z hX (remote_on hZ hPfit)
    rw [← he] at hc
    simpa only [StarAlgEquiv.symm_apply_apply] using hc.map e.conjStarAlgEquiv.symm
  have hle := Contact.localized_le hV hPfit hloc fun X hX => by
    rw [Light.Plane.realize_observe]
    exact Light.Plane.observe_mem hν hV ht hP hX
  rw [← he]
  exact hle (conjugate_mem e hY)

/-- Every nonempty open window contains a ball whose sufficiently short
real-time translates remain in the window algebra. -/
theorem TimedExterior.room {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (h : TimedExterior hν (nested_le U hW) ht)
    {D : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty) :
    Recovery.Plane.Protect.Room hν hW ht D := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
