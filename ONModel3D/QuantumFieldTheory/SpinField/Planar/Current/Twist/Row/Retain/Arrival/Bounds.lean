module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vertex

/-! A local comparison on the common panel. The multiplicative error
in the two upper bounds tends to zero with the dyadic index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential)
open Height.Wave (Space)
open scoped ENNReal Topology
open Bridge.Chain.Lattice (vertex)
open Threshold (twoPoint_nonneg)


def factor (v : ℕ) : ℝ := 1 + 1/((v:ℝ)+1)

structure Bounds (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) : Prop where
  lower : ∀ x ∈ S.panel v, ∀ z ∈ S.panel v,
    twoPoint ν (S.loc x - S.loc z) / 2 ≤ response S.graph S.q x z
  upper : ∀ x ∈ S.panel v, ∀ z ∈ S.panel v,
    response S.graph S.q x z ≤ factor v * twoPoint ν (S.loc x - S.loc z)
  marked : ∀ x ∈ S.panel v, ∀ y ∈ S.panel v, ∀ z ∈ S.panel v,
    pairResponse S.graph S.q x y z ≤ factor v * vertex ν (S.loc x) (S.loc y) (S.loc z)

theorem factor_pos (v : ℕ) : 0 < factor v := by unfold factor; positivity

theorem factor_le (v : ℕ) : factor v ≤ 2 := by
  have h := (div_le_one (by positivity : 0 < (v:ℝ)+1)).mpr (by simp : 1 ≤ (v:ℝ)+1)
  unfold factor
  linarith only [h]

theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  rw [add_zero] at h
  exact h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {v : ℕ}

theorem Bounds.twice (h : S.Bounds ν v) (hν : IsFreeBoundaryState betaChi ν)
    (x : S.I) (hx : x ∈ S.panel v) (z : S.I) (hz : z ∈ S.panel v) :
    response S.graph S.q x z ≤ 2 * twoPoint ν (S.loc x - S.loc z) :=
  (h.upper x hx z hz).trans (mul_le_mul_of_nonneg_right (factor_le _) (twoPoint_nonneg hν _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
