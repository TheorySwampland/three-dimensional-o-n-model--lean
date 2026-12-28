module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair

/-!
# The invisible cubic level and its lowerings

Only two prediction levels enter the argument. Every lowering of a
cubic source is a degree-two invisible source. Its zero free predictions
make it zero as a vector in the positive plane form.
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

structure Level (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] where
  act : Action E
  law : act.Law
  H : ℝ → Form E
  residual : Module.End ℝ E
  heat : act.Heat H residual
  upper : Submodule ℝ E
  lower : Submodule ℝ E
  top : Layer.Model ν n upper 3 H
  bottom : Layer.Model ν n lower 2 H
  quiet : ∀ x, (top.left x).Invisible ν (magneticTests z)
  quietLower : ∀ x, (bottom.left x).Invisible ν (magneticTests z)
  singlet : ∀ x, (top.left x).Singlet
  reflected : ∀ x, (top.right x).Singlet
  dilate : ∀ x ∈ upper, act.D x ∈ upper
  rotate : ∀ i x, x ∈ upper → act.T i x ∈ upper
  descent : ∀ i x, x ∈ upper → act.K i x ∈ lower
  J : Tier.Space → Module.End ℝ E
  mirror : ∀ v, Tier.Normal v → ∀ x ∈ upper, J v x ∈ upper
  mirrorD : ∀ v, Tier.Normal v → ∀ x, J v (act.D x) = act.D (J v x)
  mirrorSpin : ∀ v, Tier.Normal v → ∀ x, J v (act.casimir x) = act.casimir (J v x)

namespace Level

variable (T : Level ν z n E)

theorem closed_rotation (x : E) (hx : x ∈ T.upper) : T.act.casimir x ∈ T.upper :=
  T.upper.neg_mem (T.upper.sum_mem fun i _ => T.rotate i _ (T.rotate i _ hx))

theorem kill (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hv : LowerVacuum ν (magneticTests z))
    (h4 : Fourth ν a) (ha : 2 < a)
    (hx : x ∈ T.upper) (i : Fin 3) : T.act.K i x = 0 :=
  T.bottom.lower hν ht hn (T.heat.positive 1 one_pos) hv h4 ha
    (T.quietLower ⟨_, T.descent i _ hx⟩) le_rfl

/-- One nonzero aligned vector yields a primary of a definite spin
and bounded energy in the same polarization space. -/
theorem primary (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hv : LowerVacuum ν (magneticTests z))
    (h4 : Fourth ν a) (ha : 2 < a)
    (hb : T.act.Radial B) (hx : x ∈ T.upper) (hA : Tier.Aligned T.J c x) :
    ∃ (y : E) (d : ℝ) (m : ℕ), y ∈ T.upper ∧ Tier.Aligned T.J c y ∧
      T.act.Primary d y ∧ T.act.Spin m y ∧ d ≤ 3 := by
  have : FiniteDimensional ℝ T.upper := T.top.finite hν ht hn (T.heat.positive 1 one_pos)
  obtain ⟨y, d, m, hy, hne, he, hs⟩ := common hb T.law (L := T.upper)
    (U := block T.upper T.J c) inf_le_left
    (fun _ hz => block_map T.act.D T.dilate T.mirrorD hz)
    (fun _ hz => block_map T.act.casimirMap T.closed_rotation T.mirrorSpin hz)
    T.rotate (block_mem hx hA) hA.ne
  have hp : T.act.Primary d y := ⟨he, T.kill hν ht hn hv h4 ha hy.1⟩
  exact ⟨y, d, m, hy.1, aligned hy hne, hp, hs,
    T.heat.degree_le hp hne (T.top.growth hν ht hn ⟨y, hy.1⟩)⟩

end Level

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
