module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Detect
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Positive rescaling leaves the clearance ratio and cone constants unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic

open Metric Set Cut
open Refined.Transverse (outside_scaled)
open scoped Pointwise

variable {N : Set ℂ} {c z : ℂ} {d b t : ℝ} {k : ℕ}

private theorem round (h : RoundAt N z b) (ht : 0 < t) :
    RoundAt (t • N) (t • z) (t*b) := by
  obtain ⟨p,r,hr,he,hp⟩ := h
  refine ⟨t • p,t*r,mul_le_mul_of_nonneg_left hr ht.le,?_,?_⟩
  · rw [dist_smul₀,Real.norm_of_nonneg ht.le,he]
  rcases hp with hp|hp
  · left
    simpa only [smul_set_inter₀ ht.ne',smul_ball ht.ne',Real.norm_of_nonneg ht.le] using
      congrArg (fun A : Set ℂ => t • A) hp
  right
  simpa only [smul_set_inter₀ ht.ne',outside_scaled ht,smul_ball ht.ne',Real.norm_of_nonneg ht.le]
    using congrArg (fun A : Set ℂ => t • A) hp

def scale (g : Chart N c d b k) (ht : 0 < t) : Chart (t • N) (t • c) (t*d) b k where
  opened := g.opened.smul₀ ht.ne'
  cross := g.cross.scale ht
  pos := g.pos
  slope := g.slope
  margin := by
    change 1000*b*(t*d) ≤ t*g.cross.margin
    linarith only [mul_le_mul_of_nonneg_left g.margin ht.le]
  count := Finset.card_image_le.trans g.count
  separated := by
    intro z hz y hy h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_smul₀,Real.norm_of_nonneg ht.le]
    linarith only [mul_le_mul_of_nonneg_left
      (g.separated p hp q hq (fun he => h (congrArg (t • ·) he))) ht.le]
  circle := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [mul_left_comm (100*b)]
    exact round (g.circle p hp) ht

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}

theorem Detects.placed (h : Detects M Ω) (ht : 0 < t) :
    Detects (Level.placed M t) Ω := by
  intro β hβ k
  obtain ⟨C,hC,hb⟩ := h β hβ k
  refine ⟨C,hC,?_⟩
  intro N S T c d b h g h₁ h₂ p r hp hi
  have hm : 1000*β*(t*d) ≤ (scale g ht).cross.margin := by
    change 1000*β*(t*d) ≤ t*g.cross.margin
    linarith only [mul_le_mul_of_nonneg_left h₂ ht.le]
  have hw : t • ball c (2*d) ⊆ t • ball p r := image_mono hi
  rw [smul_ball ht.ne',smul_ball ht.ne',Real.norm_of_nonneg ht.le,mul_left_comm t 2] at hw
  have hr := hb _ _ _ _ _ _ (h.scale ht) (scale g ht) h₁ hm _ _ (mul_pos ht hp) hw
  have he : Level.placed M t (ball p r) = M (ball (t • p) (t*r)) := by
    change M (t • ball p r) = _
    rw [smul_ball ht.ne',Real.norm_of_nonneg ht.le]
  rw [he]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic
end
