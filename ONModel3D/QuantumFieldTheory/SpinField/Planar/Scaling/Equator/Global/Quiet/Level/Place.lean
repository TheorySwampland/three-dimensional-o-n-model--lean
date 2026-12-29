module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refine
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart.Label
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The planar net read at another length keeps its locality, its circular
seams and every rotation about the origin. The orbit radius of a latitude
in the patch is positive, so the source tables may be refined there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Set Metric Real
open Loop (patch)
open UniqueCFT.Entropy.Sweep (CircleCover PlanarLocal PlanarMap magnify)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {s : ℝ}

theorem Seamless.placed (h : Seamless M) (hs : 0 < s) : Seamless (placed M s) where
  planar := by
    refine ⟨fun A B hab => h.planar.isotone (image_mono hab),fun {A B} hd => ?_,
      fun A ho hb => h.planar.matrix _ (ho.smul₀ hs.ne') (hb.smul₀ s)⟩
    apply h.planar.locality
    change Disjoint (s • A) (s • B)
    rw [← preimage_smul_inv₀ hs.ne', ← preimage_smul_inv₀ hs.ne']
    exact hd.preimage _
  cover r hr A ho hb c T ht := by
    apply h.cover (s*r) (mul_pos hs hr) _ (ho.smul₀ hs.ne') (hb.smul₀ s) (s • c)
    have he : s • sphere c r = sphere (s • c) (s*r) := by
      rw [smul_sphere' hs.ne', Real.norm_of_nonneg hs.le]
    rw [← he, ← smul_set_sdiff₀ hs.ne']
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨d,hd,ha,hm⟩ := ht z hz
    refine ⟨‖s‖ * d,mul_pos (norm_pos_iff.mpr hs.ne') hd,?_,?_⟩
    · rw [← smul_ball hs.ne']
      exact (smul_set_subset_smul_set_iff₀ hs.ne').mpr ha
    · rw [← smul_ball hs.ne']
      exact hm

theorem Round.placed (h : Round ξ M) (hs : 0 < s) : Round ξ (placed M s) := fun a => by
  obtain ⟨u,hu,hm⟩ := h a
  refine ⟨u,hu,fun A ho hb => ?_⟩
  have he : s • (rotation a ⁻¹' A) = rotation a ⁻¹' (s • A) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_preimage, mem_preimage,
      mem_smul_set_iff_inv_smul_mem₀ hs.ne', map_smul]
  change M (s • (rotation a ⁻¹' A)) = _
  rw [he]
  exact hm _ (ho.smul₀ hs.ne') (hb.smul₀ s)

theorem ratio_mem {z : ℝ × ℝ} (hz : z ∈ patch) : Loop.Ratio.radius z ∈ Ioo (1:ℝ) 2 :=
  Chart.interior_ratio hz

theorem orbit_pos {z : ℝ × ℝ} (hz : z ∈ patch) : 0 < orbit z := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz
  have hp := pi_gt_three
  have hs : 0 < sin z.1 := sin_pos_of_pos_of_lt_pi (by linarith only [h₁,hp]) (by linarith only [h₂,hp])
  have hc : -(1/50) ≤ cos z.1 := by
    have h := (abs_le.mp (abs_sin_le_abs (x := π/2 - z.1))).1
    rw [sin_pi_div_two_sub] at h
    exact le_trans (neg_le_neg (abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩)) h
  have hq := pow_le_pow_left₀ (by linarith only [h₃] : 0 ≤ z.2) h₄.le 2
  have hd : 0 < cos z.2 + cos z.1 := by
    linarith only [hc,hq,one_sub_sq_div_two_le_cos (x := z.2)]
  exact div_pos (mul_pos two_pos hs) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
