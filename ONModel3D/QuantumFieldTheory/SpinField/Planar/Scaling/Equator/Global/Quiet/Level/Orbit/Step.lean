module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Passage
import Mathlib.Tactic.Linarith

/-! The two straight shoulders can be rounded independently. The
second modification leaves the first certificate unchanged. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric
open Strong.Edge (coord band)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {Z : VonNeumannAlgebra H}
    {c : ℂ} {N U A : Set ℂ} {s e C : ℝ}

local notation "𝓜" => planeNet G.net

def Flat (N : Set ℂ) (c : ℂ) (s : ℝ) :=
  ∀ z ∈ frontier N, dist z c < 18*s → |(coord c 1 z).im| ≤ s

theorem Flat.clip (h : Flat N c s) (ha : IsOpen A)
    (he : ∀ z ∉ A, z ∈ closure (aperture c s e)) : Flat (N ∩ A) c s := by
  intro z hz hd
  by_cases hm : z ∈ A
  · apply h z _ hd
    refine ⟨closure_mono inter_subset_left hz.1,fun hi => hz.2 ?_⟩
    rw [interior_inter,ha.interior_eq]
    exact ⟨hi,hm⟩
  exact (aperture_bounds (he z hm)).2

theorem step (h : Pivot.Uniform x 𝓜 C) (m : Seamless 𝓜) (v : Vacuum x)
    (hr : Corner.Rotations G ξ)
    (hn : Sides N c 1 s) (hc : ‖c‖ ≤ 3) (hs : 24*s ≤ 1) (hN : Seam 𝓜 (frontier N))
    (ho : IsOpen U) (hi : N ⊆ U) (hy : U \ closure N ⊆ closedBall c (6*s))
    (hz : Apart (𝓜 U) Z) (hf : Apart Z (𝓜 (ball c (24*s)))) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ ENNReal.ofReal C := by
  have p : Passage 𝓜 N U Z c s := ⟨hn.pos,hn.opened,ho,hi,hN,hy,hz⟩
  have g : Flat N c s := hn.flat
  have hm : |(-1:ℝ)| = 1 := by norm_num
  refine p.round m hr v hm (hn.shoulders _ hm) ?_
  intro A ha he q hA
  have hp : Shoulder (N ∩ A) c 1 s 1 := by
    refine (hn.shoulders _ abs_one).change fun z hz => and_iff_left ?_
    by_contra h
    linarith only [(aperture_bounds (he z h)).1,hz.1.1,hn.pos]
  refine q.round m hr v abs_one hp ?_
  intro B hb he' q' hB
  refine h.step m v (a := 1) ⟨hn.pos,q'.first,(g.clip ha he).clip hb he',?_⟩
    hc hs q'.rim q'.last q'.lower q'.central q'.apart hf
  intro e he''
  rcases (abs_eq zero_le_one).mp he'' with rfl|rfl
  · exact hB
  refine Pivot.shoulder_change hA fun z hz => and_iff_left ?_
  by_contra h
  linarith only [(aperture_bounds (he' z h)).1,hz.1.1,hn.pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
