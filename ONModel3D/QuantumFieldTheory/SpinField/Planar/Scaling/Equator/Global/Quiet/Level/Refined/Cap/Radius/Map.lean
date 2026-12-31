module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Normalize
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Transfer the two bounded-chart duality tests through a similarity.
No covariance of unbounded regions is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric Filter
open Loop.Time
open Cell (Dilates InteriorExact ExteriorExact)
open UniqueCFT.Entropy.PulseWord.Algebra (truncateRail_eq)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {A E : Set ℂ} {s : ℝ}

def zoom (c : ℂ) (hs : 0 < s) : ℂ ≃ₜ ℂ :=
  (Homeomorph.smulOfNeZero s hs.ne' : ℂ ≃ₜ ℂ).trans (Homeomorph.addRight c)

theorem zoom_eq (c : ℂ) (hs : 0 < s) : ⇑(zoom c hs) = Rim.chart c s 1 := by
  funext z
  change s • z + c = _
  simp only [Rim.chart,Corner.Chart.placePlane,rotation_apply,Circle.coe_one,one_mul]

theorem zoom_acts (q : Lower.Source G τ V) (hd : Dilates G) (c : ℂ) (hs : 0 < s) :
    PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (zoom c hs) := by
  rw [zoom_eq]
  exact Rim.chart_map q hd hs 1 c

theorem zoom_ball (c : ℂ) (hs : 0 < s) (r : ℝ) :
    zoom c hs ⁻¹' ball c r = ball 0 (r/s) := by
  rw [zoom_eq]
  exact Rim.chart_ball hs (by simp [Rim.chart,Corner.Chart.placePlane]) r

private theorem inj (U : Motion H) : Function.Injective (conjugate U) :=
  Function.LeftInverse.injective (conjugate_inv U)

variable {e : ℂ ≃ₜ ℂ}

theorem inner (h : PlanarMap Ω M M e)
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (he : IsOpen E) (hf : Bornology.IsBounded E) :
    InteriorExact M (e ⁻¹' A) (e ⁻¹' E) ↔ InteriorExact M A E := by
  obtain ⟨U,_,hu⟩ := h
  rw [InteriorExact,InteriorExact,← e.preimage_closure,← preimage_sdiff,hu A ha hb,hu E he hf,
    hu _ (ha.sdiff isClosed_closure) (hb.subset sdiff_subset),truncateRail_eq,truncateRail_eq,
    conjugate_commutant,← UniqueCFT.Entropy.PulseWord.Algebra.conjugate_join,conjugate_commutant,(inj U).eq_iff]

theorem outer (h : PlanarMap Ω M M e)
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (he : IsOpen E) (hf : Bornology.IsBounded E) :
    ExteriorExact M (e ⁻¹' A) (e ⁻¹' E) ↔ ExteriorExact M A E := by
  obtain ⟨U,_,hu⟩ := h
  rw [ExteriorExact,ExteriorExact,← e.preimage_closure,← preimage_sdiff,hu A ha hb,hu E he hf,
    hu _ (ha.sdiff isClosed_closure) (hb.subset sdiff_subset),conjugate_commutant,
    conjugate_commutant,← UniqueCFT.Entropy.PulseWord.Algebra.conjugate_join,(inj U).eq_iff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
end
