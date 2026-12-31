module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two successive finite observations suffice for uniform contraction along the remaining updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


def cost (μ : FieldLaw 2) (P Q : Reader A) :=
  ∫ ω, Variation (signed P Q) ω ∂μ.toMeasure

def energy (μ : FieldLaw 2) (P Q : Reader A) :=
  ∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure

theorem triangle (μ : FieldLaw 2) (P Q U : Reader A) :
    cost μ P U ≤ cost μ P Q + cost μ Q U := by
  unfold cost
  have hp := discrepancy_integrable μ P Q
  have hq := discrepancy_integrable μ Q U
  rw [← integral_add hp hq]
  refine integral_mono (discrepancy_integrable μ P U) (hp.add hq) fun ω => ?_
  simp only [Variation,signed,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem cost_le (hr : 0 ≤ r) (h : energy μ P Q ≤ r^2) :
    cost μ P Q ≤ r := by
  have hm : MemLp (Variation (signed P Q)) 2 μ.toMeasure := by
    refine MemLp.of_bound (discrepancy_integrable μ P Q).aestronglyMeasurable 2
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (variation_nonneg _ _)]
    exact discrepancy _ _
  exact le_of_sq_le_sq (le_trans (StatisticalMechanics.Stiffness.Stem.sq_integral_le hm) h) hr

abbrev chain (Δ : ℝ) (K : Channel (width m) A) (U : Reader A) (n : ℕ) :=
  (Letter.Packet.Sensor.step Δ K)^[n+1] U

def Basin (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A)
    (U : Reader A) (δ : ℝ) : Prop :=
  ∃ n, ∃ ε > (0:ℝ), cost μ (chain Δ K U n) U < δ-3*ε ∧
    energy μ (chain Δ K U (n+1)) (chain Δ K U n) < ε^2

/-- The first entry need only be tested at two successive finite updates. -/
theorem Basin.tail (h : Basin μ Δ K U δ)
    (ht : ∀ n, cost μ (chain Δ K U (n+1)) U < δ → cost μ (chain Δ K U n) U < δ →
      Contracts μ Δ K (chain Δ K U (n+1)) (chain Δ K U n)) :
    ∃ N, ∃ ε > (0:ℝ), ∀ n : ℕ, cost μ (chain Δ K U (n+N)) U ≤ δ-ε ∧
      cost μ (chain Δ K U (n+N+1)) (chain Δ K U (n+N)) ≤ ε*(1/2)^n := by
  obtain ⟨N,ε,hε,hn,he⟩ := h
  let X (n : ℕ) := chain Δ K U (n+N)
  let r (n : ℕ) := ε*(1/2)^n
  have hr (n) : 0 ≤ r n := by unfold r; positivity
  have hs (n) : X (n+1) = Letter.Packet.Sensor.step Δ K (X n) := by
    unfold X chain
    rw [Nat.add_right_comm n 1 N,Function.iterate_succ_apply']
  have hi (n : ℕ) : cost μ (X n) U ≤ δ-ε - 2*r n ∧
      energy μ (X (n+1)) (X n) ≤ (r n)^2 := by
    induction n with
    | zero =>
      simp only [X,r,zero_add,add_comm 1 N,pow_zero,mul_one]
      exact ⟨by linarith only [hn],he.le⟩
    | succ n ih =>
      have hp := (triangle μ (X (n+1)) (X n) U).trans
        (add_le_add (cost_le (hr n) ih.2) ih.1)
      have ht' := ht (n+N)
      rw [← Nat.add_right_comm n 1 N] at ht'
      have hu : Contracts μ Δ K (X (n+1)) (X n) :=
        ht' (show cost μ (X (n+1)) U < δ by linarith only [hp,hr n,hε])
          (show cost μ (X n) U < δ by linarith only [ih.1,hr n,hε])
      have hv : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
      rw [hv]
      refine ⟨by linarith only [hp],?_⟩
      have hw : energy μ (X (n+1+1)) (X (n+1)) ≤ energy μ (X (n+1)) (X n) / 4 := by
        exact (congrArg₂ (energy μ) (hs (n+1)) (hs n)).trans_le hu
      exact hw.trans ((div_le_div_of_nonneg_right ih.2 (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by ring))
  refine ⟨N,ε,hε,fun n => ?_⟩
  rw [← Nat.add_right_comm n 1 N]
  exact ⟨(hi n).1.trans (sub_le_self _ (mul_nonneg (by norm_num) (hr n))),
    cost_le (hr n) (hi n).2⟩

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
