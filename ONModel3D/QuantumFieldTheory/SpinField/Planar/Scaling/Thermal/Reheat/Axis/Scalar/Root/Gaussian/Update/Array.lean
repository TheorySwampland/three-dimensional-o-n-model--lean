module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Window

/-! The signed array of increments at the inserted anchor satisfies
a single bound on its total variation, uniform over the location,
polarization, temperature and both surrounding laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest)

local notation "Ω" => SpinConfiguration 2

namespace Update

structure ArrayBound (b : Length.Band) (r : ℕ) (V : Site → Observable) (p : ℕ) (L : ℝ) :
    Prop where
  localize : ∀ u ∈ box r, ScalarTest (box r) (V u)
  centered : ∀ u ∈ box r, (∫ σ, V u σ ∂(XY.freeState b).toMeasure) = 0
  reflect : ∀ u ∈ box r, ∀ σ, V (-u) (σ ∘ Neg.neg) = V u σ
  cost : ∀ μ, Input b r μ → lpNorm (size r V) p μ.toMeasure ≤ L

end Update

namespace Design

def arrayCost (d : Design) (p : ℕ) :=
  9 * (d.k : ℝ)^3 * (Nets.capacity d.k * (2 * (3 * Grid.momentPrice
    (Nets.rate d.k d.window) (Nets.budget d.k d.window) (Nets.capacity d.k) p))) * 4 ^ 27

theorem arrayCost_pos (d : Design) (p : ℕ) : 0 < d.arrayCost p := by
  have hk : 0 < (d.k : ℝ) := lt_of_lt_of_le (by norm_num) d.hk
  have h₁ := Nets.capacity_pos d.k
  have h₂ := Grid.momentPrice_pos (Nets.rate_pos d.window d.k)
    (Nets.budget_one d.window d.k) h₁ p
  unfold arrayCost
  positivity

namespace Pair

variable {d : Design} {a : Spacing} {j : ℕ} {N : Nets}
    (h : d.Pair a j N) (b : Length.Band) (c : Part)

include h

theorem depth (e : Bool) : N.depth e ≤ 4 * d.trim (j+1) := by
  simpa only [trim,schedule_at] using h.scales.depth_upper d.hA e

theorem increment_bound {p : ℕ} (hp : 1 ≤ p) :
    Gaussian.Update.ArrayBound b (2*N.reach) (d.increment N b c) p
      (d.arrayCost p * (span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27) := by
  refine ⟨fun u _ => ⟨(h.local_increment b c u).1,
    Gaussian.Update.difference_rotate N d.window b c u,(h.local_increment b c u).2.1⟩,
    fun u _ => (h.local_increment b c u).2.2,
    fun u _ => reflected b c u,?_⟩
  intro μ hμ
  have hi := N.intensity_sum h.scales.coarse h.scales.fine h.scales.adjacent
  rw [length_at] at hi
  have hh := Gaussian.Update.massPrice_pos N d.window p
  have hm := d.trim_one (j+1)
  refine (Gaussian.Update.difference_moment N d.window b h.scales.comparable hp c
    le_rfl h.depth hμ).trans ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ Gaussian.Update.massPrice N d.window p * (4*d.trim (j+1))^27)).trans_eq ?_
  rw [Gaussian.Update.massPrice,Gaussian.Update.price,h.count,mul_pow (4:ℝ)]
  unfold arrayCost
  ring

end Pair
end Design

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
