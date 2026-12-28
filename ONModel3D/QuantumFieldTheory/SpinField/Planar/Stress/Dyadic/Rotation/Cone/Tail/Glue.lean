module

public import OSReconstruction.SCV.LocalContinuousEOW
public import Mathlib.Analysis.Complex.Order

/-!
# Continuation of a boundary germ across the frequency axis

Apply the one-variable continuous edge-of-the-wedge theorem on a
small disk. Its rectangle form of Morera's theorem only needs the
boundary values on the real diameter. Extend the resulting function
along the positive imaginary segment using the upper branch.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal
open EOW


variable {U : Set ℂ} {b : ℝ} {F G : ℂ → ℂ}

private theorem diameter {r : ℝ} (hr : 0 < r)
    (hp : DifferentiableOn ℂ F (ball 0 r ∩ UpperHalfPlane))
    (hm : DifferentiableOn ℂ G LowerHalfPlane)
    (hF : ContinuousOn F (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hG : ContinuousOn G {z : ℂ | z.im ≤ 0})
    (he : ∀ t : ℝ, |t| < r → F t = G t) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 r) ∧
      (∀ z ∈ ball (0:ℂ) r ∩ UpperHalfPlane, H z = F z) ∧
      ∀ t : ℝ, |t| < r → H t = G t := by
  have heq : ball (((-r + r) / 2 : ℝ) : ℂ) ((r - -r) / 2) = ball 0 r := by
    congr 1 <;> push_cast <;> ring
  have hc {t : ℝ} (ht : |t| < r) :
      Tendsto F (𝓝[{z : ℂ | 0 ≤ z.im}] (t:ℂ)) (𝓝 (F t)) := by
    have hb : (t:ℂ) ∈ ball (0:ℂ) r := by simpa using ht
    have hd := hF (x := (t:ℂ)) ⟨hb, by simp⟩
    rw [ContinuousWithinAt, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb))] at hd
    exact hd
  have hlow {t : ℝ} : Tendsto G (𝓝[LowerHalfPlane] (t:ℂ)) (𝓝 (G t)) :=
    (hG (x := (t:ℂ)) (by simp)).mono (fun _ hz => (show _ < (0:ℝ) from hz).le)
  have hp' : DifferentiableOn ℂ F
      (ball (((-r+r)/2:ℝ):ℂ) ((r - -r)/2) ∩ UpperHalfPlane) := by rwa [heq]
  obtain ⟨V,H,ho,_,_,_,hd,hu,hl,hsub⟩ := SCV.local_edge_of_the_wedge_1d
    (-r) r (by linarith) F G hp' (hm.mono inter_subset_right)
    (fun _ h₁ h₂ => (hc (abs_lt.mpr ⟨h₁,h₂⟩)).mono_left
      (nhdsWithin_mono _ (fun z hz => (show 0 < z.im from hz).le)))
    (fun _ _ _ => hlow) (fun t h₁ h₂ => he t (abs_lt.mpr ⟨h₁,h₂⟩))
    (fun _ h₁ h₂ => (hc (abs_lt.mpr ⟨h₁,h₂⟩)).mono_left
      (nhdsWithin_mono _ (fun z hz => (show z.im = 0 from hz).ge)))
  rw [heq] at hsub
  refine ⟨H, hd.mono hsub, fun _ hz => hu _ ⟨hsub hz.1,hz.2⟩, fun t ht => ?_⟩
  have hv : (t : ℂ) ∈ V := hsub (by simpa using ht)
  let w := fun a : ℝ => (t:ℂ) - a * I
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (t:ℂ)) := by
    have hh : Continuous w := by unfold w; fun_prop
    simpa [w] using ((hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), w a ∈ LowerHalfPlane := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa [w, LowerHalfPlane] using (show 0 < a from ha)
  refine tendsto_nhds_unique ((hd.continuousOn.continuousAt (ho.mem_nhds hv)).tendsto.comp hw)
    ((hlow.comp (tendsto_nhdsWithin_iff.mpr ⟨hw,hs⟩)).congr' ?_)
  exact ((hw.eventually (ho.eventually_mem hv)).and hs).mono fun _ ha => (hl _ ha).symm

/-- Glue the upper extension to the given real Fourier values. -/
theorem glue (hb : 0 < b) (hu : IsOpen U)
    (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U)
    (hp : DifferentiableOn ℂ F (U ∩ UpperHalfPlane))
    (hm : DifferentiableOn ℂ G LowerHalfPlane)
    (hF : ContinuousOn F (U ∩ {z : ℂ | 0 ≤ z.im}))
    (hG : ContinuousOn G {z : ℂ | z.im ≤ 0})
    (he : ∀ᶠ t : ℝ in 𝓝 0, F t = G t) :
    ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧
      (∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ V) ∧ DifferentiableOn ℂ H V ∧
      ∀ᶠ t : ℝ in 𝓝 0, H t = G t := by
  have h0 : (0:ℂ) ∈ U := by simpa using hs 0 ⟨le_rfl,hb.le⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h0)
  obtain ⟨s,hs',he'⟩ := Metric.eventually_nhds_iff.mp he
  let d := min r s
  have hd : 0 < d := lt_min hr hs'
  have hle : ball (0:ℂ) d ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hsub
  obtain ⟨P,hP,hpf,hpg⟩ := diameter hd (hp.mono (inter_subset_inter_left _ hle)) hm
    (hF.mono (inter_subset_inter_left _ hle)) hG
    (fun t ht => he' (by simpa only [Real.dist_eq, sub_zero] using
      (ht.trans_le (min_le_right _ _))))
  classical
  let H := fun z => if z ∈ ball (0:ℂ) d then P z else F z
  refine ⟨ball 0 d ∪ U ∩ UpperHalfPlane,H,
    isOpen_ball.union (hu.inter upperHalfPlane_isOpen), ?_, ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · left
      simpa [← h] using (mem_ball_self hd : (0:ℂ) ∈ ball 0 d)
    · exact Or.inr ⟨hs t ht, by simpa [UpperHalfPlane] using h⟩
  · refine (hP.congr (f₁ := H) (fun _ hx => ite_eq_left hx)).union_of_isOpen
      (hp.congr (f₁ := H) ?_) isOpen_ball (hu.inter upperHalfPlane_isOpen)
    intro z hz
    unfold H
    split
    · exact hpf _ ⟨by assumption,hz.2⟩
    · rfl
  filter_upwards [ball_mem_nhds (0:ℝ) hd] with t ht
  have hl : |t| < d := by simpa using ht
  rw [show H t = P t from ite_eq_left (by simpa using hl)]
  exact hpg t hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
