module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Rotate
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Result
import Mathlib.Tactic

/-! Convert the rectangular partitions to the common physical field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total fieldFactor fieldFactor_pos)
open FixedCenter.Large (prismMap)

theorem Z_eq (N L b d : ℕ+) (β h : ℝ) : Z N L b d β h =
    torusPartition N β (box L b d) * fieldFactor β (box L b d) (0 : Fin N) h := by
  rw [fieldFactor, integral_torusLaw, mul_div_cancel₀ _ (torusPartition_pos N β _).ne']
  unfold Z LeeYang.partition energy field
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [spins_eq, Real.exp_add, mul_comm]
  rfl

theorem scaled (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (ρ m t : ℝ)
    (r : ℕ) [NeZero r] {M : ℕ+} (hM : M.val = r*L.val) :
    Shape.logAt N L β ρ m r t = Real.log (Z N M L L β (Shape.field L ρ m t)) := by
  rw [Shape.logAt, Periodic.shape_partition N hβ hL (NeZero.pos r) (n := r*L.val) rfl,
    Z_eq, Real.log_mul (torusPartition_pos N β _).ne' (fieldFactor_pos _ _ _ _).ne']
  obtain ⟨u,hu⟩ := M
  change u = _ at hM
  subst u
  rfl

theorem scaled_unit (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (ρ m t : ℝ) :
    Shape.logAt N L β ρ m 1 t = Real.log (Z N L L L β (Shape.field L ρ m t)) :=
  scaled N hβ hL ρ m t 1 (one_mul _).symm

theorem scaled_le (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (ρ m t : ℝ)
    (r : ℕ) [NeZero r] :
    |Shape.logAt N L β ρ m r t - r * Shape.logAt N L β ρ m 1 t| ≤
      (r:ℝ) * I N L L L β (Shape.field L ρ m t) := by
  let M : ℕ+ := ⟨r*L.val, Nat.mul_pos (NeZero.pos r) L.pos⟩
  rw [scaled N hβ hL ρ m t r (M := M) rfl, scaled_unit N hβ hL]
  exact repeat_bound _ _ _ _ _ hL (NeZero.pos r) rfl

theorem gap_le (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (ρ m t : ℝ) :
    |Excess.gap N L β ρ m t| ≤
      2 * I N L (2*L) (2*L) β (Shape.field L ρ m t) +
        4 * I N L (2*L) L β (Shape.field L ρ m t) +
        8 * I N L L L β (Shape.field L ρ m t) := by
  have he : Even ((2*L : ℕ+).val) := even_two_mul L.val
  rw [Excess.gap, scaled_unit N hβ he, scaled_unit N hβ hL, Excess.field_double]
  exact three _ _ _ hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
