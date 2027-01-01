module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Atom
public import UniqueCFT.Entropy.Pulse.NotchTransport
public import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Positivity

/-! One polar conjugation takes every disk about its center to
the exterior of the reciprocal disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {p c : ℂ} {r b d s : ℝ}

local notation "M₀" => planeNet G.net

open UniqueCFT.Modular (modularConjugation_vacuum)
open UniqueCFT.Modular.Inclusion (mirror)

theorem inside (hd : 0 < d) : Corner.circle c 1 '' outer c d ⊆ ball c (1/d) := by
  rintro _ ⟨z,hz,rfl⟩
  have hu : d < dist z c := lt_of_not_ge fun h => hz (mem_closedBall.mpr h)
  rw [mem_ball,Corner.circle,dist_eq_norm,add_sub_cancel_left,one_pow,one_smul,Corner.flip_norm,
    ← dist_eq_norm,← one_div]
  exact one_div_lt_one_div_of_lt hd hu

theorem outside (_hd : 0 < d) :
    Corner.circle c 1 '' (ball c d \ sphere (c+1) 1) ⊆ outer c (1/d) := by
  rintro _ ⟨z,hz,rfl⟩
  have h : z ≠ c := fun e => hz.2 (by simp [e])
  rw [outer,mem_compl_iff,mem_closedBall,not_le,Corner.circle,dist_eq_norm,
    add_sub_cancel_left,one_pow,one_smul,Corner.flip_norm,← dist_eq_norm,← one_div]
  exact one_div_lt_one_div_of_lt (dist_pos.mpr h) (mem_ball.mp hz.1)

theorem inverse (m : Seamless M₀) (hc : Corner.Circles G) (c : ℂ) :
    ∃ J : Conjugation H, J.act G.vacuum = G.vacuum ∧
      ∀ d : ℝ, 0 < d → J.image (M₀ (ball c d)) = (M₀ (ball c (1/d))).commutant := by
  obtain ⟨k,hk⟩ := hc c 1 one_pos
  let J := mirror k
  refine ⟨J,modularConjugation_vacuum _ _,fun d hd => le_antisymm ?_ ?_⟩
  · have h₂ : c ∉ ball c d \ sphere (c+1) 1 := fun hh => hh.2 (by simp)
    have h₃ := congrArg (mirror k).image
      ((Refined.Cell.circle m (c+1) one_pos).remove (A := ball c d) isOpen_ball isBounded_ball)
    rw [Read.Price.disk m hc _ (by positivity),h₃,hk _ (isOpen_ball.sdiff isClosed_sphere) h₂]
    exact m.planar.isotone (outside hd)
  have h₁ : J.image (M₀ (ball c d)).commutant ≤ M₀ (ball c (1/d)) := by
    have he : c ∉ outer c d := fun h => h (mem_closedBall_self hd.le)
    rw [Read.Price.disk m hc _ hd]
    exact (hk _ isClosed_closedBall.isOpen_compl he).trans_le (m.planar.isotone (inside hd))
  rw [J.image_commutant] at h₁
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
