module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Triangle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two time translation blocks are a finite conjugate heat
coefficient and its adjoint. Both act on the full physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

def lower (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (d : ℝ) : H →L[ℂ] H :=
  (2:ℝ)^d • (part (unitRadial J l p) (d-1)).comp
    ((bend J l p 1).comp (part (unitRadial J l p) d))

def raise (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (d : ℝ) : H →L[ℂ] H :=
  (lower J l p (d+1)).adjoint

theorem lower_apply (d : ℝ) (x : H) :
    lower J l p d x = (2:ℝ)^d • part T (d-1) (bend J l p 1 (part T d x)) := rfl

theorem lower_mem (d : ℝ) (x : H) : lower J l p d x ∈ layer T (d-1) := by
  rw [lower_apply, ← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (part_mem T _ _)

theorem lower_other (hs : Levels (unitRadial J l p)) (hx : x ∈ layer T e) (hne : d ≠ e) :
    lower J l p d x = 0 := by
  rw [lower_apply, part_other hs.symmetric hx hne, map_zero, map_zero, smul_zero]

theorem raise_pair (d : ℝ) (x y : H) :
    ⟪raise J l p d x, y⟫_ℂ = ⟪x, lower J l p (d+1) y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem lower_pair (d : ℝ) (x y : H) :
    ⟪lower J l p d x, y⟫_ℂ = ⟪x, raise J l p (d-1) y⟫_ℂ := by
  rw [raise, sub_add_cancel, ContinuousLinearMap.adjoint_inner_right]

theorem lower_adjoint (d : ℝ) :
    lower J l p d = (raise J l p (d-1)).adjoint := by
  rw [raise, sub_add_cancel, ContinuousLinearMap.adjoint_adjoint]

attribute [local instance] layer_complete

theorem raise_mem (d : ℝ) (x : H) : raise J l p d x ∈ layer T (d+1) := by
  apply Submodule.starProjection_eq_self_iff.mp
  apply ext_inner_right ℂ
  intro y
  rw [Submodule.inner_starProjection_left_eq_right, raise_pair, raise_pair, lower_apply,
    lower_apply, ← part, part_self (part_mem T (d+1) y)]

theorem bend_adjacent (hh : Heats J l p) (hs : Levels (unitRadial J l p)) (hx : x ∈ layer T d)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    t⁻¹ • part T (d-1) (bend J l p t x) = (1+t)^(-d) • lower J l p d x := by
  have ht₀ := ht.1
  rw [bend_part_reduce hh hs hx _ ht.1 ht.2, lower_apply, part_self hx,
    smul_smul, smul_smul, show d-(d-1) = 1 by ring, Real.rpow_one, one_add_one_eq_two,
    one_mul, Real.rpow_sub_one (by positivity), Real.div_rpow zero_le_two (by positivity),
    Real.rpow_neg (by positivity)]
  congr 1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
