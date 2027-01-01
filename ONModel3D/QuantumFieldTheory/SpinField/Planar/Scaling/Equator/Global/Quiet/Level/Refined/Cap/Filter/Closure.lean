module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Total
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! The self-adjoint quarter vectors are dense in the real subspace
fixed by modular conjugation. Test the annihilator against the
self-adjoint part of each local operator and its imaginary multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H}

open Thermal.Dose.Transport.Physical.Quarter (atMid mid mid_add mid_smul mid_swap mid_local_total)

variable (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)

theorem quarter_eq (X : Row.self M) :
    Row.quarter u v X = atMid (standard u v) (X.val Ω) := by
  change Quarter.test u v X.val (π/2) = _
  rw [Quarter.test,X.property.2,Quarter.along,atMid,mid,Complex.ofReal_div,Complex.ofReal_ofNat]

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem real_flip (S : StandardSubspace H) (x y : H) :
    ⟪polar S x,polar S y⟫_ℝ = ⟪x,y⟫_ℝ :=
  (polarReal S).inner_map_map x y

theorem annihilator (hw : x ∈ (LinearMap.range (Row.quarter u v))ᗮ) :
    x + polar (standard u v) x = 0 := by
  let S := standard u v
  let w := x + polar S x
  have hr (A : H →L[ℂ] H) (ha : A ∈ M) : (⟪w,atMid S (A Ω)⟫_ℂ).re = 0 := by
    let X : Row.self M := ⟨A + star A,add_mem ha (star_mem ha),by rw [star_add,star_star,add_comm]⟩
    have ht : ⟪Row.quarter u v X,x⟫_ℝ = 0 := hw _ ⟨X,rfl⟩
    rw [quarter_eq] at ht
    change ⟪atMid S (A Ω + star A Ω),x⟫_ℝ = 0 at ht
    rw [mid_add (local_graph u v ha) (local_graph u v (star_mem ha)),inner_add_left] at ht
    have he := real_flip S (atMid S (star A Ω)) x
    rw [mid_swap (local_graph u v (star_mem ha)),star_star] at he
    change ⟪x + polar S x,atMid S (A Ω)⟫_ℝ = 0
    rw [real_inner_comm,inner_add_right,he]
    exact ht
  refine mid_local_total (M := M) ⟨u,v⟩ fun A hA => ?_
  have hi := hr (Complex.I • A) (M.toStarSubalgebra.smul_mem hA _)
  rw [_root_.smul_apply,mid_smul (local_graph u v hA),inner_smul_right,
    Complex.I_mul_re,neg_eq_zero] at hi
  exact Complex.ext (hr A hA) hi

theorem dense (hz : polar (standard u v) z = z) :
    z ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro x hx
  have he := real_flip (standard u v) x z
  rw [hz] at he
  have hh := congrArg (fun y => ⟪y,z⟫_ℝ) (annihilator u v hx)
  rw [inner_add_left,he,inner_zero_left] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
