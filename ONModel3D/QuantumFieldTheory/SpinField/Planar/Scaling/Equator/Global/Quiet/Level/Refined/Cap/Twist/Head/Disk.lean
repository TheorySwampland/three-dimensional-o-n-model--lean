module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Scale
import Mathlib.Tactic.Positivity

/-! Increase the bounded truncation of the exterior to the full disk commutant. The mutual information bound retains the packet coefficient. -/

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

open UniqueCFT.Entropy.Isolated (planeNet_openLimit)

variable [TopologicalSpace.SeparableSpace H]

theorem ordinary (hm : Seamless M₀) (hx : ‖x‖ = 1) (hr : b ≤ r)
    (hf : FiniteInfo x (M₀ (outer c r)) (M₀ (ball c b)))
    (h : ∀ n : ℕ, chargeAt x (M₀ ∅) (M₀ (outer c r ∩ ball 0 n)) (M₀ (ball c b)) ≤
      ENNReal.ofReal C) (hC : 0 ≤ C) :
    mutualInfo x (M₀ (outer c r)) (M₀ (ball c b)) ≤ C := by
  have ha : Apart (M₀ (outer c r)) (M₀ (ball c b)) :=
    hm.planar.locality (disjoint_left.mpr fun _ hz hy =>
      hz (mem_closedBall.mpr ((mem_ball.mp hy).le.trans hr)))
  have hh : Form.Triple (M₀ ∅) (M₀ (outer c r)) (M₀ (ball c b)) :=
    ⟨hm.planar.matrix _ isOpen_empty Bornology.isBounded_empty,
      Strong.Opening.open_matrix hm.planar (planeNet_openLimit G.net) isClosed_closedBall.isOpen_compl,
      hm.planar.matrix _ isOpen_ball isBounded_ball,hm.planar.locality (by simp),
      hm.planar.locality (by simp),ha⟩
  have hu : M₀ ∅ ≤ M₀ (outer c r) := hm.planar.isotone (empty_subset _)
  have he : (⋃ n : ℕ, outer c r ∩ ball (0:ℂ) n) = outer c r := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
    exact mem_iUnion.mpr ⟨n,hz,mem_ball.mpr hn⟩
  have ht := Pivot.open_charge hm hx (A := fun n : ℕ => outer c r ∩ ball (0:ℂ) n)
    (fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h)))
    (fun _ => isClosed_closedBall.isOpen_compl.inter isOpen_ball) he (empty_subset _) ha h
  rw [mutual_swap hx ha,← Parity.ordinary hx hh
    (hm.planar.locality (by simp)) hu (hf.swap hx ha),Parity.delta,
    show join (M₀ ∅) (M₀ (outer c r)) = M₀ (outer c r) from
      le_antisymm (join_le.mpr ⟨hu,le_rfl⟩) (le_join_right ..)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hC)

theorem disk (hm : Seamless M₀) (hc : Corner.Circles G) (hC : 0 ≤ C)
    (hr : 0 < r) (hb : b ≤ r)
    (hg : ∀ n : ℕ, Growth (M₀ (ball c r)) G.vacuum (M₀ ∅)
      (M₀ (outer c r ∩ ball 0 n)) (M₀ (ball c b)) C 30) :
    Price (M₀ (ball c r)) G.vacuum (M₀ (ball c r)).commutant (M₀ (ball c b)) C := by
  intro u hu Y hy hn hx hi
  rw [Read.Price.disk hm hc _ hr] at hi ⊢
  refine ordinary hm hx hb hi (fun n => ?_) (mul_nonneg hC (pow_nonneg (zero_le_one.trans hu) _))
  have hh := hg n u hu Y hy hn hx
  have hs : M₀ ∅ ≤ M₀ (outer c r ∩ ball 0 n) := hm.planar.isotone (empty_subset _)
  rwa [show join (M₀ ∅) (M₀ (outer c r ∩ ball 0 n)) = M₀ (outer c r ∩ ball 0 n) from
    le_antisymm (join_le.mpr ⟨hs,le_rfl⟩) (le_join_right ..)] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
