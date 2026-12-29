module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Record

/-! Read a local observable at its own record. The normalization uses
its spherical projection in the original state at the current mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

open StatisticalMechanics
open History.Moment (DX)

variable {ν : Bond.State} {ρ K M : ℝ} {r n : ℕ} {X : Bond.Observable}

structure Active (ν : Bond.State) (ρ K M : ℝ) (r n : ℕ) (X : Bond.Observable) : Prop where
  localize : DependsOn X (box r : Set Site)
  envelope : ∀ σ, |X σ| ≤ K
  base : K*(r:ℝ)^ρ ≤ M*(width 1 n)^ρ*DX ν X (width 1 n)
  retain : ∀ t : ℝ, r ≤ t → t ≤ width 1 n →
    t^ρ*DX ν X t ≤ M*(width 1 n)^ρ*DX ν X (width 1 n)

def source (ν : Bond.State) (n : ℕ) (X : Bond.Observable) :=
  (DX ν X (width 1 n))⁻¹ • predicted ν (width 1 n) X

def stage (ν : Bond.State) (n : ℕ) (X : Bond.Observable) : Bond.Observable :=
  ⟨fun σ => resample betaChi (ball ((n:ℝ)/16)) X σ / DX ν X (width 1 n),
    (continuous_resample betaChi (ball ((n:ℝ)/16)) X).div_const _⟩

theorem Active.pos (ha : Active ν ρ K M r n X) (hK : 0 < K) (hM : 0 < M)
    (hr : 0 < r) : 0 < DX ν X (width 1 n) := by
  have hp : 0 ≤ width 1 n := by rw [width]; positivity
  exact pos_of_mul_pos_right
    ((mul_pos hK (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _)).trans_le ha.base)
    (mul_nonneg hM.le (Real.rpow_nonneg hp _))

theorem Active.source_norm (ha : Active ν ρ K M r n X) (hK : 0 < K) (hM : 0 < M)
    (hr : 0 < r) : ‖source ν n X‖ = 1 := by
  have hp := ha.pos hK hM hr
  rw [source,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable
end
