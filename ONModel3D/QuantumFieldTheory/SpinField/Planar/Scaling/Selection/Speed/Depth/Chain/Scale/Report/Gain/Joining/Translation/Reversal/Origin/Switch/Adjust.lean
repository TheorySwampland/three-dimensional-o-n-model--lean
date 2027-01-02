module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Product
import Mathlib.Tactic.Ring

/-! Enlarging a packet envelope only attenuates the common descendant readings and their physical baselines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset
open Precision.Partition (Objects)
open Turn
open Turn.Draw (Marked)
open scoped Classical

variable {m M j N : ℕ} {H q q' K K' ρ B x y : ℝ}
    {X V : Finset Site} {P : Objects}
    {u v : ℕ → Finset Site → ℝ}

open Translation.Packet (packets)
open Acceleration.Register (support)
open Turn.Draw (output)

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {E : ℕ → Objects} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

open Stress.Fixed.Construction.Mesh.Root.Block (index)

def attenuated (G : ℕ → Finset Site → ℝ → ℝ → Prop)
    (j : ℕ) (V : Finset Site) (x z : ℝ) :=
  ∃ c a b : ℝ, |c| ≤ 1 ∧ G j V a b ∧ x = c*a ∧ z = c*b

theorem attenuated_end {c a b : ℝ} (hc : |c| ≤ 1) (h : |a| ≤ B ∧ b = a) :
    |c*a| ≤ B ∧ c*b = c*a := by
  rw [abs_mul,h.2]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hc).trans h.1,rfl⟩

theorem Carried.adjust (h : Carried A H E u N B G) (d : Discount ρ u v) :
    Carried A H E v N B (attenuated G) where
  finish V x z := by
    rintro ⟨c,a,b,hc,h₁,rfl,rfl⟩
    exact attenuated_end hc (h.finish V a b h₁)
  split j hj V x z := by
    rintro ⟨c,a,b,hc,h₁,rfl,rfl⟩
    rcases h.split j hj V a b h₁ with h₀|⟨D,f,g,hg,ha,hn⟩
    · exact .inl (attenuated_end hc h₀)
    let w := fun p => c * packetRatio ρ u v j ∅ p
    refine .inr ⟨D,fun p => w p * f p,fun p => w p * g p,?_,?_,?_⟩
    · simp only [w,hg,empty_ratio,mul_one]
    · rw [ha,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 ∈ packets H D
      · rw [ite_eq_left hp,ite_eq_left hp,d.ordinary j p (f p)]
        unfold w
        ring
      simp only [ite_eq_right hp,mul_zero]
    · intro p hP hD
      refine ⟨w p,f p,g p,?_,hn p hP hD,rfl,rfl⟩
      change |c * packetRatio ρ u v j ∅ p| ≤ 1
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (d.contraction _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
