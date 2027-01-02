module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One circular boundary is enough for all compact truncations of the exterior. The packet estimate is uniform in their outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

def cost (C d : ℝ) := C * (1/d)^2 * Log.loss d 30

def Local (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (ε C : ℝ) : Prop :=
  ∀ {d b r : ℝ} {c : ℂ}, d ∈ Ioo (0:ℝ) ε → d ≤ 1 → ‖c‖ ≤ 1 →
    d^4 ≤ b → b ≤ 1 → b + 100*d ≤ r → ∀ n : ℝ,
    Growth (M (ball c r)) Ω (M ∅) (M (outer c r ∩ ball 0 n)) (M (ball c b)) (cost C d) 30

theorem local_price [TopologicalSpace.SeparableSpace H] (hm : Seamless M)
    (h : Read.Dyadic.Detects M Ω) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Local M Ω ε C := by
  obtain ⟨ε,C,he,hC,hp⟩ := Packet.uniform hm h 1
  refine ⟨ε,C,he,hC,?_⟩
  intro d b r c hd h₀ hc hb hb' hr n
  let K : Finset (ℂ × ℝ) := {(c,b)}
  have hf : Clearance.Family K d 20 1 := by
    refine ⟨by simp [K],?_,?_,?_⟩
    · simpa [K] using hb
    · simp [K]
      linarith only [hb']
    simp [K]
  have hs : Packet.Shape K d ∅ (ball c b) (outer c r ∩ ball 0 n) := by
    refine ⟨isOpen_empty,isOpen_ball,isClosed_closedBall.isOpen_compl.inter isOpen_ball,
      Bornology.isBounded_empty,isBounded_ball,isBounded_ball.subset inter_subset_right,
      by simp,by simp,by simp [Piece.Edge],
      Piece.edge (show (c,b) ∈ K by simp [K]),?_⟩
    intro z hz w hw
    have hh : r < dist w c := lt_of_not_ge fun h => hw.1 (mem_closedBall.mpr h)
    linarith only [hd.1,hr,mem_ball.mp hz,hh,dist_triangle w z c,dist_comm z w]
  refine hp (p := c) (w := 1) hd h₀ le_rfl (hc.trans one_le_two) hf ?_ hs ?_ ?_ ?_
  · simp [K]
    linarith only [hb']
  · exact fun _ hz => (mem_ball.mp hz).le.trans hb'
  · intro z hz
    rw [← dist_zero_right]
    linarith only [dist_triangle z c 0,dist_zero_right c,mem_ball.mp hz,hb',hc]
  intro z hz
  refine hm.planar.isotone fun w hw => mem_ball.mpr ?_
  linarith only [dist_triangle w z c,mem_ball.mp hz,mem_ball.mp hw,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
