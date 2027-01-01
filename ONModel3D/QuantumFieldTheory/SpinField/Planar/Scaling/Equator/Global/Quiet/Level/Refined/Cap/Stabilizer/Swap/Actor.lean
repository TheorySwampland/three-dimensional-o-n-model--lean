module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Vector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The actual unitary interchanges the algebra of each concentric disk with the commutant of its reciprocal disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology Pointwise

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Cut (outer)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {v Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
local notation "W" => placed (planeNet G.net) s

theorem actor (hs : 0 < s)
    (h : Actor (planeNet G.net) G.vacuum U (s • c) (s*b)) :
    Actor W G.vacuum U c b := by
  refine ⟨h.1,fun A ho hc => ?_⟩
  have hp : s • c ∉ s • A := by rwa [smul_mem_smul_set_iff₀ hs.ne']
  change conjugate U (planeNet G.net (s • A)) = planeNet G.net (s • (φ '' A))
  rw [h.2 _ (ho.smul₀ hs.ne') hp]
  change planeNet G.net (circle (s • c) (s*b) '' ((fun z : ℂ => s • z) '' A)) =
    planeNet G.net ((fun z : ℂ => s • z) '' (φ '' A))
  simp only [image_image,scale_circle hs]

theorem reflect (h : Actor (planeNet G.net) G.vacuum U c b)
    (m : Seamless (planeNet G.net)) (hc : Corner.Circles G)
    (hi : 0 < i) (ho : 0 < o) (he : i*o = b^2) :
    conjugate U (planeNet G.net (ball c i)) = (planeNet G.net (ball c o)).commutant := by
  refine le_antisymm ?_ ?_
  · have hm : c ∉ ball c i \ sphere (c+1) 1 := fun hx => hx.2 (by simp)
    have hu := congrArg (conjugate U)
      ((Cell.circle m (c+1) one_pos).remove (A := ball c i) isOpen_ball isBounded_ball)
    rw [Read.Price.disk m hc _ ho,hu,h.2 _ (isOpen_ball.sdiff isClosed_sphere) hm]
    apply m.planar.isotone
    rintro _ ⟨x,hx,rfl⟩
    have hn : x ≠ c := fun h => hx.2 (by simp [h])
    rw [outer,mem_compl_iff,mem_closedBall,not_le,distance,lt_div_iff₀ (dist_pos.mpr hn),← he,
      mul_comm i o]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hx.1) ho
  have hh : conjugate U (planeNet G.net (ball c i)).commutant ≤ planeNet G.net (ball c o) := by
    have hv : c ∉ outer c i := fun h => h (mem_closedBall_self hi.le)
    rw [Read.Price.disk m hc _ hi,h.2 (outer c i) isClosed_closedBall.isOpen_compl hv]
    apply m.planar.isotone
    rintro _ ⟨x,hx,rfl⟩
    have hl : i < dist x c := lt_of_not_ge fun h => hx (mem_closedBall.mpr h)
    rw [mem_ball,distance,div_lt_iff₀ (hi.trans hl),← he,mul_comm i o]
    exact mul_lt_mul_of_pos_left hl ho
  rw [← conjugate_commutant] at hh
  simpa only [VonNeumannAlgebra.commutant_commutant] using UniqueCFT.Entropy.PulseWord.Algebra.anti hh

theorem disks (h : Actor (planeNet G.net) G.vacuum U (s • c) (s*b))
    (m : Seamless (planeNet G.net)) (hc : Corner.Circles G)
    (hs : 0 < s) (hi : 0 < i) (ho : 0 < o) (he : i*o = b^2) :
    conjugate U (W (ball c i)) = (W (ball c o)).commutant := by
  rw [Scalar.position hs,Scalar.position hs]
  exact reflect h m hc (mul_pos hs hi) (mul_pos hs ho) (by rw [mul_mul_mul_comm,he]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
