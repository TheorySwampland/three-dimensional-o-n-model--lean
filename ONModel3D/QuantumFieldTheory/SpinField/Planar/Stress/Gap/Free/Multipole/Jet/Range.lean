module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Balance
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

/-! # The charged module in the reflection space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (F : Section W H)

/-- The range carries the reflected form after all zero norms have
been removed. A linear section is used only to define the action. -/
abbrev Range := ↥(LinearMap.range (eval F))

def lift : Test W H →ₗ[ℝ] Range F := (eval F).rangeRestrict

def pick : Range F →ₗ[ℝ] Test W H :=
  ((eval F).rangeRestrict.exists_rightInverse_of_surjective (eval F).range_rangeRestrict).choose

theorem lift_pick (x : Range F) : lift F (pick F x) = x :=
  DFunLike.congr_fun
    ((eval F).rangeRestrict.exists_rightInverse_of_surjective
      (eval F).range_rangeRestrict).choose_spec x

def through (u : Module.End ℝ (Test W H)) : Module.End ℝ (Range F) :=
  (lift F).comp (u.comp (pick F))

theorem form_lift (J L : Test W H) :
    ⟪lift F J,lift F L⟫_ℝ = form F J L := rfl

theorem through_lift {u v : Module.End ℝ (Test W H)}
    (h : ∀ J L, form F (u J) L = form F J (v L)) (J : Test W H) :
    through F u (lift F J) = lift F (u J) := by
  apply ext_inner_right ℝ
  intro y
  rw [← lift_pick F y]
  change form F (u (pick F (lift F J))) (pick F y) = form F (u J) (pick F y)
  rw [h,h,← form_lift,← form_lift,lift_pick]

def onRange (A : Action W) (δ : ℝ) : Action (Range F) where
  D := through F (action A δ).D
  P i := through F ((action A δ).P i)
  K i := through F ((action A δ).K i)
  T i := through F ((action A δ).T i)

variable {F} {A : Action W} {δ : ℝ}

theorem Balanced.lift_D (hb : Balanced A δ F) (ha : A.Law) (J : Test W H) :
    (onRange F A δ).D (lift F J) = lift F ((action A δ).D J) :=
  through_lift F (hb.symmetric ha) J

theorem Balanced.lift_P (hb : Balanced A δ F) (i : Fin 3) (J : Test W H) :
    (onRange F A δ).P i (lift F J) = lift F ((action A δ).P i J) :=
  through_lift F (hb.adj i) J

theorem Balanced.lift_K (hb : Balanced A δ F) (i : Fin 3) (J : Test W H) :
    (onRange F A δ).K i (lift F J) = lift F ((action A δ).K i J) :=
  through_lift F (hb.reverse i) J

theorem Balanced.lift_T (hb : Balanced A δ F) (ha : A.Law) (i : Fin 3) (J : Test W H) :
    (onRange F A δ).T i (lift F J) = lift F ((action A δ).T i J) :=
  through_lift F (v := -(action A δ).T i) (by
    intro J L
    rw [LinearMap.neg_apply,map_neg]
    exact hb.skew ha i J L) J

theorem Balanced.lift_M (hb : Balanced A δ F) (ha : A.Law) (i j : Fin 3) (J : Test W H) :
    (onRange F A δ).M i j (lift F J) = lift F ((action A δ).M i j J) := by
  fin_cases i <;> fin_cases j <;>
    simp [Action.M,hb.lift_T ha]

theorem exists_test (y : Range F) : ∃ J, lift F J = y := ⟨_,lift_pick F y⟩

theorem Balanced.law (hb : Balanced A δ F) (ha : A.Law) : (onRange F A δ).Law := by
  have hl := Jet.law (δ := δ) (H := H) ha
  constructor
  · intro i y
    obtain ⟨J,rfl⟩ := exists_test y
    rw [hb.lift_P,hb.lift_D ha,hb.lift_D ha,hb.lift_P,hl.dp,map_add]
  · intro i y
    obtain ⟨J,rfl⟩ := exists_test y
    rw [hb.lift_K,hb.lift_D ha,hb.lift_D ha,hb.lift_K,hl.dk,map_sub]
  · intro i y
    obtain ⟨J,rfl⟩ := exists_test y
    rw [hb.lift_T ha,hb.lift_D ha,hb.lift_D ha,hb.lift_T ha,hl.dt]
  · intro i j y
    obtain ⟨J,rfl⟩ := exists_test y
    simp only [hb.lift_D ha,hb.lift_P,hb.lift_K,hb.lift_M ha]
    rw [hl.kp]
    split_ifs <;> simp only [map_add,map_smul,map_sub,map_zero]
  · intro i j y
    obtain ⟨J,rfl⟩ := exists_test y
    simp only [hb.lift_K,hl.kk i j]
  · intro i j k y
    obtain ⟨J,rfl⟩ := exists_test y
    simp only [hb.lift_P,hb.lift_M ha]
    rw [hl.mp]
    split_ifs <;> simp only [map_add,map_sub,map_zero]
  · intro i j k y
    obtain ⟨J,rfl⟩ := exists_test y
    simp only [hb.lift_K,hb.lift_M ha]
    rw [hl.rotateK]
    split_ifs <;> simp only [map_add,map_sub,map_zero]
  intro i j y
  obtain ⟨J,rfl⟩ := exists_test y
  simp only [hb.lift_T ha,hb.lift_M ha,← map_sub,hl.bracket,map_neg]

def pairing (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Form H :=
  LinearMap.mk₂ ℝ (fun x y : H => ⟪x,y⟫_ℝ)
    (fun _ _ _ => inner_add_left ..) (fun _ _ _ => real_inner_smul_left ..)
    (fun _ _ _ => inner_add_right ..) (fun _ _ _ => real_inner_smul_right ..)

theorem Balanced.radial (hb : Balanced A δ F) :
    (onRange F A δ).Radial (pairing (Range F)) := by
  refine ⟨⟨fun _ _ => real_inner_comm ..,fun x hx => ?_⟩,?_⟩
  · change 0 < ⟪x,x⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  intro i x y
  obtain ⟨J,rfl⟩ := exists_test x
  obtain ⟨L,rfl⟩ := exists_test y
  rw [hb.lift_P,hb.lift_K]
  exact hb.adj i J L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
