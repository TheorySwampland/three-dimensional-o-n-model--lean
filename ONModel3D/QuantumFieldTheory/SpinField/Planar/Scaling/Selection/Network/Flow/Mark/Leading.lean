module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Decay

/-! A leading vector is tested on the exterior linear forms. These bounds are stable under taking linear combinations at either end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic.Germ (WeakBound)
open Slot (bound_mul)

variable {J X : Type} [CommRing J] [Algebra ℝ J] [AddCommGroup X] [Module J X]
    {γ : ℝ} {h : J} {T : Module.End J X} {x y z w : X} {O P : X →ₗ[J] J}

/-- A bound on each scalar coordinate of the remainder at the chosen radius. -/
def Asymptotic (T : Module.End J X) (γ : ℝ) (h : J) (x z : X) (O : X →ₗ[J] J) : Prop :=
  WeakBound fun n : ℕ => γ^n • (O ((T^n) x) - h^n * O z)

private theorem weak_add {a b : ℕ → J} (ha : WeakBound a) (hb : WeakBound b) :
    WeakBound (fun n => a n + b n) := by
  intro μ
  obtain ⟨A,hA⟩ := ha μ
  obtain ⟨B,hB⟩ := hb μ
  refine ⟨A+B,fun n => ?_⟩
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hA n) (hB n))

private theorem scale_reorder (a c x y : J) (b : ℝ) :
    b • (c*x - a*(c*y)) = c * (b • (x-a*y)) := by
  rw [mul_left_comm a c,← mul_sub,mul_smul_comm]

namespace Asymptotic

theorem input_add (ha : Asymptotic T γ h x z O) (hb : Asymptotic T γ h y w O) :
    Asymptotic T γ h (x+y) (z+w) O := by
  unfold Asymptotic
  simp only [map_add,mul_add,add_sub_add_comm,smul_add]
  exact weak_add ha hb

theorem input_smul (ha : Asymptotic T γ h x z O) (c : J) :
    Asymptotic T γ h (c • x) (c • z) O := by
  unfold Asymptotic
  simp only [map_smul,smul_eq_mul,scale_reorder]
  exact bound_mul c ha

theorem input_zero : Asymptotic T γ h 0 0 O := by
  intro μ
  exact ⟨0,fun _ => by simp⟩

theorem output_add (ha : Asymptotic T γ h x z O) (hb : Asymptotic T γ h x z P) :
    Asymptotic T γ h x z (O+P) := by
  unfold Asymptotic
  simp only [LinearMap.add_apply,mul_add,add_sub_add_comm,smul_add]
  exact weak_add ha hb

theorem output_smul (ha : Asymptotic T γ h x z O) (c : J) :
    Asymptotic T γ h x z (c • O) := by
  unfold Asymptotic
  simp only [LinearMap.smul_apply,smul_eq_mul,scale_reorder]
  exact bound_mul c ha

theorem output_zero : Asymptotic T γ h x z 0 := by
  intro μ
  exact ⟨0,fun _ => by simp⟩

end Asymptotic

def tests (T : Module.End J X) (γ : ℝ) (h : J) (x z : X) :
    Submodule J (X →ₗ[J] J) where
  carrier := {O | Asymptotic T γ h x z O}
  zero_mem' := Asymptotic.output_zero
  add_mem' := fun ha hb => Asymptotic.output_add ha hb
  smul_mem' := fun c _ ha => Asymptotic.output_smul ha c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
