module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Net
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Locality, rigid motions and circular seams in the units of one radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open Sweep
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {s : ℝ}

theorem plane_smul (N : Net H) (s : ℝ) (A : Set ℂ) :
    planeNet (units N s) A = planeNet N (exp s • A) := by
  have hs := (exp_pos s).ne'
  have h := plane s N isOpen_interior (isOpen_interior.smul₀ hs)
    (smul_mem_smul_set_iff₀ hs (interior A))
  simp only [planeNet, interior_interior, interior_smul₀ hs] at h ⊢
  exact h

theorem planar (h : PlanarLocal (planeNet N)) (s : ℝ) :
    PlanarLocal (planeNet (units N s)) where
  isotone := planeNet_monotone _
  locality {A B} hd := by
    rw [plane_smul,plane_smul]
    apply h.locality
    rw [← preimage_smul_inv₀ (exp_pos s).ne',← preimage_smul_inv₀ (exp_pos s).ne']
    exact hd.preimage _
  matrix A ho hb := by
    rw [plane_smul]
    exact h.matrix _ (ho.smul₀ (exp_pos s).ne') (hb.smul₀ _)

theorem rigid (h : PlanarRigid Ω (planeNet N)) (s : ℝ) :
    PlanarRigid Ω (planeNet (units N s)) := by
  intro a v
  obtain ⟨u,hu,hw⟩ := h a (exp s • v)
  refine ⟨u,hu,fun A ho hb => ?_⟩
  have hs := (exp_pos s).ne'
  rw [plane_smul,plane_smul,← hw _ (ho.smul₀ hs) (hb.smul₀ _)]
  congr 1
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hs,mem_preimage,mem_preimage,
    mem_smul_set_iff_inv_smul_mem₀ hs,smul_sub, inv_smul_smul₀ hs,map_smul]

/-- The seam in a unit disk is the physical seam at radius `exp s`.
No unitary implementing the change of length is needed. -/
theorem circle (h : CircleCover (planeNet N) (exp s)) :
    CircleCover (planeNet (units N s)) 1 := by
  intro A ho hb c T ht
  have hs := (exp_pos s).ne'
  rw [plane_smul]
  apply h _ (ho.smul₀ hs) (hb.smul₀ _) (exp s • c)
  have he : exp s • sphere c 1 = sphere (exp s • c) (exp s) := by
    rw [smul_sphere' hs, Real.norm_of_nonneg (exp_pos s).le, mul_one]
  rw [← he,← smul_set_sdiff₀ hs]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d,hd,ha,hm⟩ := ht z hz
  rw [plane_smul] at hm
  refine ⟨‖exp s‖ * d, mul_pos (norm_pos_iff.mpr hs) hd, ?_, ?_⟩
  · rw [← smul_ball hs]
    exact (smul_set_subset_smul_set_iff₀ hs).mpr ha
  · rwa [← smul_ball hs]

theorem straight (hΩ : ‖Ω‖ = 1) (hl : PlanarLocal (planeNet N))
    (hr : PlanarRigid Ω (planeNet N)) (hc : CircleCover (planeNet N) (exp s)) :
    StraightNet Ω (planeNet (units N s)) 1 :=
  (planar hl s).straight hΩ (rigid hr s) (circle hc)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
