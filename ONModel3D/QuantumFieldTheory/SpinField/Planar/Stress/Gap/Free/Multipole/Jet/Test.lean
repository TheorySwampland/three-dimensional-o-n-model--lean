module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Lie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A charge insertion and one moving magnetic point

A section is linear in the insertion and smooth at every nonzero
point of the open ball. Its values elsewhere are set to zero so
the infinitesimal actions are endomorphisms of the same module. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Good (z : Point 2) : Prop := z ≠ 0 ∧ radius z < 1

theorem Good.open_set : IsOpen {z | Good z} :=
  (isOpen_ne_fun continuous_id continuous_const).inter (isOpen_lt Geometry.continuous_radius continuous_const)

theorem Good.near {z : Point 2} (hz : Good z) : ∀ᶠ t in 𝓝 z, Good t :=
  Good.open_set.mem_nhds hz

def bundle (W H : Type) [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Submodule ℝ (W →ₗ[ℝ] Point 2 → H) where
  carrier := {F | ∀ x z, (Good z → ContDiffAt ℝ ∞ (F x) z) ∧ (¬ Good z → F x z = 0)}
  zero_mem' := fun _ _ => ⟨fun _ => contDiffAt_const,fun _ => rfl⟩
  add_mem' := by
    intro F G hf hg x z
    exact ⟨fun hz => ((hf x z).1 hz).add ((hg x z).1 hz),
      fun hz => by change F x z + G x z = _; rw [(hf x z).2 hz,(hg x z).2 hz,add_zero]⟩
  smul_mem' := by
    intro c F hf x z
    exact ⟨fun hz => contDiffAt_const.smul ((hf x z).1 hz),
      fun hz => by change c • F x z = _; rw [(hf x z).2 hz,smul_zero]⟩

abbrev Section (W H : Type) [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] := ↥(bundle W H)

variable {z : Point 2}

theorem smooth (F : Section W H) (x : W) (hz : Good z) :
    ContDiffAt ℝ ∞ (F.val x) z := (F.property x z).1 hz

theorem diff (F : Section W H) (x : W) (hz : Good z) :
    DifferentiableAt ℝ (F.val x) z := (smooth F x hz).differentiableAt (by simp)

theorem ext {F G : Section W H} (h : ∀ x z, Good z → F.val x z = G.val x z) :
    F = G := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  funext z
  by_cases hz : Good z
  · exact h x z hz
  rw [(F.property x z).2 hz,(G.property x z).2 hz]

def rate (δ : ℝ) : Velocity → Point 2 → ℝ
  | .P _ => fun _ => 0
  | .D => fun _ => δ
  | .M _ _ => fun _ => 0
  | .K i => fun z => -2 * δ * z i

theorem smooth_rate (δ : ℝ) (v : Velocity) : ContDiff ℝ ∞ (rate δ v) := by
  cases v <;> simp only [rate] <;> fun_prop

variable (A : Action W) (δ : ℝ) (v : Velocity)

/-- The two terms other than the action on the fixed label are
the magnetic derivative and its scalar conformal weight. -/
def value (F : Section W H) (x : W) (z : Point 2) :=
  F.val (v.act A x) z + fderiv ℝ (F.val x) z (v.field z) + rate δ v z • F.val x z

theorem smooth_value (F : Section W H) (x : W) (hz : Good z) :
    ContDiffAt ℝ ∞ (value A δ v F x) z :=
  ((smooth F _ hz).add (((smooth F x hz).fderiv_right (m := ∞) (by simp)).clm_apply
    v.smooth.contDiffAt)).add ((smooth_rate δ v).contDiffAt.smul (smooth F x hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
