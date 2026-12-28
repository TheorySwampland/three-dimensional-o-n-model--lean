module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Positive

/-! # Propagation of the compensated reflection inequality

The two translation identities turn mixed spatial derivatives into
matrix elements on cyclic subspaces. Their convergent rectangular
Taylor expansions transport the unit axial square to every finite
configuration on the positive side of the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {m : ℕ} {d : ℝ} {a b z : Space} {x y : E}
    (R : Residual A U J H m d)

theorem K_analytic (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) : AnalyticAt ℝ (fun w => R.K a w x y) z :=
  R.analytic _ hx _ (R.C_mem ha hy) z hz

theorem K_first (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) (u : Space) :
    fderiv ℝ (fun w => R.K a w x y) z u = R.K a z (R.L u x) y :=
  R.first _ hx _ (R.C_mem ha hy) z hz u

theorem K_second (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) (v : Space) :
    fderiv ℝ (fun w => R.K a w x y) z (turn a v) = R.K a z x (R.L v y) := by
  have he := R.reflectL _ ha v _ hy
  change R.C a (R.L v y) = -R.L (turn a v) (R.C a y) at he
  rw [R.K_apply,he,map_neg]
  exact R.second _ hx _ (R.C_mem ha hy) z hz _

theorem power_mem (hx : x ∈ isotype A m d) (u : Space) (n : ℕ) :
    (R.L u ^ n) x ∈ isotype A m d :=
  Jet.orbit_le hx (R.stable u) (Jet.power_mem _ (Jet.orbit_mem _ _))

theorem entries (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (u v : Space) :
    Jet.System (fun i j z => R.K a z ((R.L u ^ i) x) ((R.L v ^ j) y)) u (turn a v) := by
  refine ⟨fun i j _ hz => R.K_analytic ha (R.power_mem hx u i) (R.power_mem hy v j) hz,
    fun i j z hz => ?_, fun i j z hz => ?_⟩
  · rw [pow_succ',mul_apply_eq_comp]
    exact R.K_first ha (R.power_mem hx _ _) (R.power_mem hy _ _) hz u
  · rw [pow_succ',mul_apply_eq_comp]
    exact R.K_second ha (R.power_mem hx _ _) (R.power_mem hy _ _) hz v

theorem moves (ha : Normal a) : Jet.Moves (isotype A m d) (R.K a) a R.L := by
  refine ⟨R.stable,fun _ hx _ hy _ hz => (R.K_analytic ha hx hy hz).continuousAt, ?_⟩
  intro X hX Y hY u v w hw
  filter_upwards [(R.entries ha hX hY u v).local_sum hw] with t ht
  intro b hb e he
  exact Jet.advance_orbit (fun i j => Jet.advance_power (ht i j)) hb he

theorem positive (ha : Normal a) : Jet.Positive (isotype A m d) (R.K a) a :=
  (R.moves ha).positive ha.unit fun _ hx => R.K_unit ha hx

end Residual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
