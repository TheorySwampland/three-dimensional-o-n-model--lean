module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Expression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A reference test uses the unconditional law of the same joint record. This test and the two marginal tests share a coefficient bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}
local notation "w₀" => fun o => T.joint o
local notation "ρ" => fun o => unitSeries (g (T.joint o)) x
local notation "A₀" => fun o i => unitSeries (g (T.marginal o i)) x
local notation "B₀" => fun i => unitSeries (g (T.pair i)) x
local notation "F" => fun o i => T.leg g o i x


variable (hz : Record T q Z) (hp : T.Positive q.mean)
include hz hp in
theorem prior : Reporting q T.atoms (mass T q) (fixed T q) := by
  refine ⟨fun o ho y => (hp.joint o ho).le,?_,?_⟩
  · intro y
    change (∑ o ∈ T.atoms, ∑ t, q.mass t*T.joint o t) = 1
    rw [sum_comm]
    simp only [← mul_sum,hz.joint.total,mul_one,q.total]
  intro o _
  change (∑ t, q.mass t * mass T q o) = _
  rw [← sum_mul,q.total,one_mul]

include hz in
theorem joint_bound (hZ : 1 ≤ Z) (o : T.Ω) (ho : o ∈ T.atoms) (y : ↥T.sites → A) :
    |T.joint o y| ≤ Z^2*T.joint o y := by
  rw [abs_of_nonneg (hz.joint.nonneg o ho y)]
  exact le_mul_of_one_le_left (hz.joint.nonneg o ho y) (one_le_pow₀ hZ)

include hz in
theorem point_bound (hZ : 1 ≤ Z) (i : T.I) (hi : i ∈ T.legs) (o : T.Ω)
    (ho : o ∈ T.atoms) (y : ↥T.sites → A) :
    |marked T q i o y| ≤ Z^2*marginal T q i o y :=
  (hz.point i hi o ho y).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hZ two_ne_zero)
    ((hz.single i hi).nonneg o ho y))

include hz in
theorem margin_bound (hZ : 1 ≤ Z) (i : T.I) (hi : i ∈ T.legs) (o : T.Ω)
    (ho : o ∈ T.atoms) (y : ↥T.sites → A) :
    |marginal T q i o y| ≤ Z^2*marginal T q i o y := by
  have hm := (hz.single i hi).nonneg o ho y
  rw [abs_of_nonneg hm]
  exact le_mul_of_one_le_left hm (one_le_pow₀ hZ)

include hz hp in
theorem pair_bound (i : T.I) (hi : i ∈ T.legs) (o : T.Ω)
    (ho : o ∈ T.atoms) (y : ↥T.sites → A) :
    |pairTest T q i o y| ≤ Z^2*fixed T q o y := by
  have hm : 0 ≤ mass T q o := (hp.joint o ho).le
  rw [pairTest,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hm,fixed,mul_comm (mass T q o)]
  exact mul_le_mul_of_nonneg_right (hz.pair i hi y) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
