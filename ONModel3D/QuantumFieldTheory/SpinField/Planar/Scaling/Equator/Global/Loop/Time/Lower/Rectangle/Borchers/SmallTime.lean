module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Slice
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Positively buffered spatial inclusions persist for sufficiently small time shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Metric
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (develop shadow position_atTime time_atTime)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}

namespace Surface

theorem stage_buffer (hs : Speed T M) (hgen : Generated M) (ho : Notch.Outer M)
    {D E : Set ℂ} (hD : Bornology.IsBounded D) (hE : IsOpen E) (hDE : closure D ⊆ E) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, |s| < d → stage T M s D ≤ M E := by
  obtain ⟨d,hd,hthick⟩ := hD.isCompact_closure.exists_cthickening_subset_open hE hDE
  have hnet : (net T hgen).alg (develop E) = M E :=
    (planeNet_open _ hE).symm.trans (plane_eq (hs.locality hgen) (compatible T hgen) ho hE)
  refine ⟨d,hd,fun s ht => ?_⟩
  have hsect : D ⊆ sectionAt s (develop E) := by
    intro z hz
    change shadow (slice s z) ⊆ E
    rw [slice_atTime,shadow,position_atTime,time_atTime]
    intro w hw
    exact hthick (mem_cthickening_of_dist_le _ z d _ (subset_closure hz)
      ((mem_closedBall.mp hw).trans ht.le))
  exact (((stage_generated hgen T s).mono hsect).trans (stage_le T M s _)).trans_eq hnet

end Surface

namespace Borchers

theorem small_time (hs : Surface.Speed T M) (hgen : Generated M) (ho : Notch.Outer M)
    {D D' E' E : Set ℂ} (hD : Bornology.IsBounded D) (hD' : IsOpen D')
    (hDD' : closure D ⊆ D') (hE' : Bornology.IsBounded E') (hE : IsOpen E)
    (hE'E : closure E' ⊆ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < 2*δ →
      (∀ a ∈ M D, translate (Surface.timeFlow T) t a ∈ M D') ∧
      (∀ b ∈ (M E).commutant, translate (Surface.timeFlow T) t b ∈ (M E').commutant) := by
  obtain ⟨d,hd,hleft⟩ := Surface.stage_buffer hs hgen ho hD hD' hDD'
  obtain ⟨e,he,hright⟩ := Surface.stage_buffer hs hgen ho hE' hE hE'E
  refine ⟨min d e/2,half_pos (lt_min hd he),?_⟩
  intro t ht
  have ht' : |t| < min d e := by linarith only [ht]
  constructor
  · intro a ha
    apply hleft t (ht'.trans_le (min_le_left d e))
    change (Surface.timeFlow T t).conjStarAlgEquiv a ∈ conjugate (Surface.timeFlow T t) (M D)
    rwa [mem_conjugate,StarAlgEquiv.symm_apply_apply]
  · intro b hb
    have htE : |-t| < e := by simpa only [abs_neg] using ht'.trans_le (min_le_right d e)
    have hrev : conjugate (Surface.timeFlow T (-t)) (M E') ≤ M E := hright (-t) htE
    have hmono : M E' ≤ conjugate (Surface.timeFlow T t) (M E) := by
      simpa only [(Surface.timeFlow T).neg,inv_inv] using conjugate_le.mp hrev
    apply anti hmono
    rw [conjugate_commutant]
    change (Surface.timeFlow T t).conjStarAlgEquiv b ∈ conjugate (Surface.timeFlow T t) (M E).commutant
    rwa [mem_conjugate,StarAlgEquiv.symm_apply_apply]

end Borchers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
