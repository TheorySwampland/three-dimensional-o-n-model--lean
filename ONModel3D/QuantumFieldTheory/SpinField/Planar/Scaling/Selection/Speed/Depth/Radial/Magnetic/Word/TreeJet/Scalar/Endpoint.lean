module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Forest.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local and next-wall predictions furnish one pair of nonnegative terminal prices at every mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J κ : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype κ]
    {k n : ℕ} {r q δ ε η M K : ℝ}
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

namespace Scalar
variable {β z G L σ : ℝ} {a : Arm.Rate}

def costs (D : Charge I) (k : ℕ) (r β : ℝ) (f : I → Direction) : PricePair where
  abs := D.mass k r f
  point := Reserve.mixed |β| (D.near k r f) (D.far k r f)
  abs_nonneg := D.mass_pos ..
  point_nonneg := add_nonneg (D.far_pos ..) (mul_nonneg (abs_nonneg _) (D.near_pos ..))

theorem next_step (h : Reserve q M a L G ε β δ)
    {g : J → Direction} (ht : Travel D E q M δ η k r f g) (he : 0 ≤ η) :
    Next a.q G ε ((1+β)*η) (costs D k r β f) (costs E k r β g) := by
  rw [Next]
  simp only [costs,abs_of_pos h.room]
  exact h.step (D.mass_pos ..) (D.near_pos ..) (D.far_pos ..) he
    ht.local_price ht.inner_price ht.outer_price

theorem start (h : Reserve q M a L G ε β δ) (hz : 0 ≤ z) (he : 0 ≤ η)
    (hD : D.Domination K) (hk : 1 ≤ K) (_hm : 0 ≤ σ)
    (hu : K*σ ≤ M) (hw : D.mass k r f ≤ σ*z + η) :
    Start G ((1+β)*(K*η)) z (costs D k r β f) := by
  have hp : 0 ≤ K := zero_le_one.trans hk
  have h₁ := hD.price k r f
  have ha : K*D.mass k r f ≤ M*z + K*η := by
    refine (mul_le_mul_of_nonneg_left hw hp).trans ?_
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hu hz) le_rfl
  rw [Start]
  simp only [costs,abs_of_pos h.room]
  exact h.open_cost hz (mul_nonneg hp he)
    ((le_mul_of_one_le_left (D.mass_pos ..) hk).trans ha) (h₁.1.trans ha) (h₁.2.trans ha)

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
