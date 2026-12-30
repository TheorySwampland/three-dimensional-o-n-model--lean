module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Unique
public import UniqueCFT.Entropy.WordConjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the real boundary action of a polar conjugation to the action
on Euclidean packets. On the middle line time reversal fixes the packet,
so a second continuation identifies the linear product of the two
conjugations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Real ComplexConjugate

def opposite (z : ℂ) : ℂ := conj z + π * I

theorem opposite_re (z : ℂ) : (opposite z).re = z.re := by simp [opposite]

theorem opposite_im (z : ℂ) : (opposite z).im = π - z.im := by
  simp [opposite]
  ring

theorem opposite_centre (r : ℝ) : opposite (centre r) = centre r := by
  apply Complex.ext
  · exact opposite_re _
  · rw [opposite_im]
    simp [centre]
    ring

theorem opposite_middle : MapsTo opposite middle middle := by
  intro z hz
  exact ⟨(opposite_re z).trans_lt hz.1,(opposite_im z).symm ▸ sub_pos.mpr hz.2.2,
    (opposite_im z).trans_lt (sub_lt_self _ hz.2.1)⟩

theorem opposite_band : MapsTo opposite band band := by
  intro z hz
  exact ⟨(opposite_re z).trans_le hz.1,(opposite_im z).symm ▸ sub_nonneg.mpr hz.2.2,
    (opposite_im z).trans_le (sub_le_self _ hz.2.1)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M C : Conjugation H} {F G A : ℂ → H}

theorem opposite_diff (M : Conjugation H) (h : DifferentiableOn ℂ G middle) :
    DifferentiableOn ℂ (fun z => M.act (G (opposite z))) middle := by
  intro z hz
  let q (u : ℂ) := u + π * I
  have hx : q (conj z) ∈ middle := opposite_middle hz
  have hd : DifferentiableAt ℂ (fun u => G (u + π * I)) (conj z) :=
    (h.differentiableAt (middle_open.mem_nhds hx)).comp _
      (differentiableAt_id.add_const _)
  exact (hd.comp_semilinear₂ M.act.toContinuousLinearEquiv.toContinuousLinearMap
    (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).differentiableWithinAt

theorem mirror_centre (hd : DifferentiableOn ℂ F middle) (hc : ContinuousOn F band)
    (hd' : DifferentiableOn ℂ G middle) (hc' : ContinuousOn G band)
    (h : ∀ r : ℝ, r < 0 → M.act (F r) = G (r + π * I)) {r : ℝ} (hr : r < 0) :
    M.act (F (centre r)) = G (centre r) := by
  have ho : Continuous opposite := by unfold opposite; fun_prop
  have he := unique_bottom hd hc (opposite_diff M hd')
    (M.act.continuous.comp_continuousOn (hc'.comp ho.continuousOn opposite_band))
    (fun t ht => by
      dsimp only [opposite]
      rw [conj_ofReal,← h t ht,M.twice]) (centre_mem hr)
  dsimp only at he
  rw [he,opposite_centre,M.twice]

theorem bridge [CompleteSpace H] (hd : DifferentiableOn ℂ F middle) (hc : ContinuousOn F band)
    (hd' : DifferentiableOn ℂ G middle) (hc' : ContinuousOn G band)
    (da : DifferentiableOn ℂ A middle) (ca : ContinuousOn A band)
    (hb : ∀ r : ℝ, r < 0 → M.act (F r) = G (r + π * I))
    (he : ∀ r : ℝ, r < 0 → C.act (F (centre r)) = F (centre r) ∧ A (centre r) = G (centre r)) :
    M.act (C.act (F 0)) = A 0 := by
  let u : H ≃ₗᵢ[ℂ] H := C.act.trans M.act
  refine unique_centre (u.toContinuousLinearEquiv.differentiable.comp_differentiableOn hd)
    (u.continuous.comp_continuousOn hc) da ca (fun r hr => ?_)
  change M.act (C.act (F (centre r))) = A (centre r)
  rw [(he r hr).1,(he r hr).2]
  exact mirror_centre hd hc hd' hc' hb hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
