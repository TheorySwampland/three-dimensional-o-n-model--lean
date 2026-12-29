module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Pure.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Spatial
import Mathlib.Tactic.Ring

/-! Purity of the true plane state forces a positive operator in the
finite-reading commutant to be scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open MeasureTheory Matrix UniqueCFT.Entropy ContinuousLinearMap
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open Light.Edge (digit digit_sum digit_dense)
open Light.Plane (Whole vacuum)
open NonGaussian (betaChi)
open scoped InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config}

local notation "Ω" => digitVacuum ν
local notation "Op" => Whole ν →L[ℂ] Whole ν

theorem scalar_of_positive (hν : IsFreeBoundaryState betaChi ν) (A : Op)
    (hA : A.IsPositive) (hAc : (1-A).IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit hν s X)) :
    ∃ c : ℂ, A = c • 1 := by
  have hcomm' (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ) :
      Commute (1-A) (digit hν s X) := by
    show (1-A) * digit hν s X = digit hν s X * (1-A)
    ext w : 1
    simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,map_sub]
    rw [show A (digit hν s X w) = digit hν s X (A w) from DFunLike.congr_fun (hcomm s X).eq w]
  let F := operatorNet hν A hA hcomm
  let G := operatorNet hν (1-A) hAc hcomm'
  have hdecomp : Decomposition (data ν) F G := by
    intro s x y
    simp only [F,G,operatorNet_density,vacuumFunctional_apply,sub_apply,one_apply_eq_self,
      inner_sub_right,add_sub_cancel]
    exact vacuum_entry_forward hν x y
  have hpure : PureState (data ν) :=
    ((Equator.Loop.Probe.Straight.Side.Exterior.spatial hν).decouples
      (Equator.Plane.Weight.free_pair hν)).pure
  obtain ⟨c,_,_,hp⟩ := hpure F G hdecomp
  have hentry {s : Finset Bit} (x y : Row s) :
      vacuumFunctional A (digit hν s (Matrix.single x y 1)) =
        (c:ℂ)*vacuumFunctional (1:Op) (digit hν s (Matrix.single x y 1)) := by
    rw [vacuumFunctional_apply (1:Op),one_apply_eq_self,vacuum_entry_forward hν x y]
    simpa only [F,operatorNet_density,Complex.ofReal_mul] using hp s x y
  have htest (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ) :
      vacuumFunctional A (digit hν s X) = (c:ℂ)*vacuumFunctional (1:Op) (digit hν s X) := by
    rw [digit_sum]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hentry]
    ring
  have he :
      (fun w : Whole ν => inner ℂ Ω (A w)) = fun w => (c:ℂ)*inner ℂ Ω w := by
    refine Continuous.ext_on (digit_dense hν) ((innerSL ℂ Ω).continuous.comp A.continuous)
      (continuous_const.mul (innerSL ℂ Ω).continuous) ?_
    rintro w ⟨s,X,rfl⟩
    simpa only [vacuumFunctional_apply,one_apply_eq_self] using htest s X
  have hΩ : A Ω = (c:ℂ) • Ω := by
    apply ext_inner_right ℂ
    intro w
    rw [hA.inner_left_eq_inner_right,inner_smul_left (𝕜 := ℂ) Ω w (c:ℂ),Complex.conj_ofReal]
    exact congrFun he w
  refine ⟨(c:ℂ),DFunLike.coe_injective (Continuous.ext_on (digit_dense hν)
    A.continuous ((c:ℂ) • (1:Op)).continuous ?_)⟩
  rintro w ⟨s,X,rfl⟩
  change A (digit hν s X Ω) = (c:ℂ) • digit hν s X Ω
  rw [← mul_apply_eq_comp,(hcomm s X).eq,mul_apply_eq_comp,hΩ,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
