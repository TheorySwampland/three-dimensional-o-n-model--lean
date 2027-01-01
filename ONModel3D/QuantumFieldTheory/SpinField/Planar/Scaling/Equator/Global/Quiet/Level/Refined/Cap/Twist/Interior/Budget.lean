module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Power
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! The complex linear combinations of a bounded segment of the orbit with a fixed total coefficient budget form a convex set over the reals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior

open Set
open scoped InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H} {x y v w : H} {B t k : ℝ} {a : ℂ}

def budget (U : ℝ → H) (B : ℝ) : Set H :=
  {w | ∃ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1) ∧
     (∑ i, ‖a i‖) ≤ B ∧ ∑ i, a i • U (t i) = w}

theorem zero (hB : 0 ≤ B) : (0:H) ∈ budget U B :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simpa using hB,by simp⟩

theorem single (ha : ‖a‖ ≤ B) (ht : |t| ≤ 1) : a • U t ∈ budget U B :=
  ⟨1,fun _ => a,fun _ => t,fun _ => ht,by simpa using ha,by simp⟩

theorem convex (U : ℝ → H) (B : ℝ) : Convex ℝ (budget U B) := by
  rintro _ ⟨m,a,s,hs,ha,rfl⟩ _ ⟨n,b,t,ht,hb,rfl⟩ r q hr hq he
  let l := Fin.append (fun i => (r:ℂ)*a i) (fun j => (q:ℂ)*b j)
  refine ⟨m+n,l,Fin.append s t,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hs i
    | right i => rw [Fin.append_right]; exact ht i
  · rw [Fin.sum_univ_add]
    simp only [l,Fin.append_left,Fin.append_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hr,Real.norm_of_nonneg hq,← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hb hq)).trans ?_
    rw [← add_mul,he,one_mul]
  rw [Fin.sum_univ_add]
  simp only [l,Fin.append_left,Fin.append_right,mul_smul,Complex.coe_smul,Finset.smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior
end
