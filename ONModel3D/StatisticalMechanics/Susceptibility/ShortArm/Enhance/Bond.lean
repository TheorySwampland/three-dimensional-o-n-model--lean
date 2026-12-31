module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Definition
public import ONModel3D.StatisticalMechanics.LeeYang.Frame
import Mathlib.Tactic

/-! Bonds involving only the empty coordinate are obtained by setting
the transverse operator to zero. This includes isolated vertices and
does not require a nonempty auxiliary set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Enhance

open LeeYang (Admits)
open ExternalField (unit)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N} {H : (I → Spin N) → ℝ}

theorem axial (hH : Admits a H) (u v : I) {b : ℝ} (hb : 0 ≤ b) :
    Admits a (fun σ => H σ + b * (σ u).val a * (σ v).val a) := by
  let U := LinearIsometryEquiv.refl ℝ (SpinSpace N)
  have hu : U (EuclideanSpace.single a 1) = (unit a).val := rfl
  have he := hH.bond hu u v (L := 0) (J := b) (by
    rw [ContinuousLinearMap.opNorm_zero]
    exact hb)
  simpa only [LeeYang.axial_rotate hu,zero_apply,inner_zero_right,add_zero]
    using he

theorem links {E : Type} (hH : Admits a H) (S : Finset E) (u v : E → I)
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    Admits a (fun σ => H σ + ∑ e ∈ S, J e * (σ (u e)).val a * (σ (v e)).val a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hH
  | @insert e S he ih =>
    convert axial ih (u e) (v e) (hJ e) using 1
    funext σ
    rw [Finset.sum_insert he,add_assoc,add_comm (J e * _ * _)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Enhance
