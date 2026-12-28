module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Plane

/-!
# From the physical plane to the radial adjoint

Strict positivity and monotonicity of the mirror pairing force every
negative prediction level to vanish. Lowering therefore makes the
special conformal exponential a finite sum on each vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

variable {T : Level ν z n E}

theorem negative (P : Layer.Model ν n L p H) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    {F : Module.End ℝ E} (hh : A.Heat H F) (hp : p < 0) : L = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨C, hc⟩ := P.growth hν ht hn ⟨x, hx⟩
  have hd : 0 < -2 * p := by linarith
  have hl : Tendsto (fun r : ℝ => C * r ^ (-2*p)) (𝓝[>] 0) (𝓝 0) := by
    have hv := (Real.continuousAt_rpow_const 0 _ (Or.inr hd.le)).tendsto.const_mul C
    simp only [Real.zero_rpow hd.ne', mul_zero] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  refine (hh.positive 1 one_pos).zero (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_) ((hh.positive 1 one_pos).nonneg x))
  filter_upwards [hc, Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
  exact (hh.monotone x hr'.1 one_pos hr'.2.le).trans hr

/-- The degree filtration is only used for the local nilpotence of
the normal lowering. Quantitative dimensions are needed at degree
three alone. -/
structure Tower (T : Level ν z n E) where
  space : ℝ → Submodule ℝ E
  model : ∀ p, Layer.Model ν n (space p) p T.H
  covers : ∀ y, ∃ p, y ∈ space p
  lower : ∀ i p x, x ∈ space p → T.act.K i x ∈ space (p-1)
  tangent : ∀ i, i ≠ 2 → ∀ x y, T.H 1 (T.act.K i x) y =
    T.H 1 x (T.act.P i y - (2 : ℝ) • T.act.M 2 i y - T.act.K i y)

theorem Tower.plane (R : Tower T) : T.act.Plane (T.H 1) := by
  refine ⟨T.heat.positive 1 one_pos, fun x y => ?_, R.tangent⟩
  simpa only [mul_one, one_pow, one_smul, add_comm, add_left_comm, add_assoc]
    using T.heat.normal 1 one_pos x y

theorem Tower.radial (R : Tower T) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) :
    ∃ B, T.act.Radial B := by
  have hL : T.act.Levels R.space :=
    ⟨fun p hp => negative (R.model p) hν ht hn T.heat hp, R.lower⟩
  exact ⟨_, R.plane.radial T.law (hL.nil R.covers 2)⟩

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
