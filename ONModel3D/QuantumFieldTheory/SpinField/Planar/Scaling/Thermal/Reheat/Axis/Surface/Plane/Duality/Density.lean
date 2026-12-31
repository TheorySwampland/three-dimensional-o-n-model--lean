module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Scalar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Scalar
import Mathlib.Tactic.Ring

/-! Purity of the row makes the digit commutant scalar. The
bicommutant theorem then yields bounded finite-digit approximants. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Matrix ContinuousLinearMap
open Surface.Plane.Edge (digit digit_sum digit_star)
open Surface.Strip (digit_dense)
open Lower.Duality (scalar_reduction complex_bounded)
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable (β : Band)

local notation "Ω" => unitVector β
local notation "Op" => Whole β →L[ℂ] Whole β

theorem scalar_of_positive (A : Op)
    (hA : A.IsPositive) (hAc : (1-A).IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit β s X)) :
    ∃ c : ℂ, A = c • 1 := by
  have hcomm' (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ) :
      Commute (1-A) (digit β s X) := by
    show (1-A) * digit β s X = digit β s X * (1-A)
    ext w : 1
    simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,map_sub]
    rw [show A (digit β s X w) = digit β s X (A w) from DFunLike.congr_fun (hcomm s X).eq w]
  let F := operatorNet β A hA hcomm
  let G := operatorNet β (1-A) hAc hcomm'
  have hdecomp : Decomposition (data (XY.freeState β)) F G := by
    intro s x y
    simp only [F,G,operatorNet_density,vacuumFunctional_apply,sub_apply,one_apply_eq_self,
      inner_sub_right,add_sub_cancel]
    exact vacuum_entry_forward β x y
  have hb := Length.in_band β.property
  have hp : IsPureGibbsState β.val (XY.freeState β) := by
    rw [XY.free_eq_plus_of_le hb.1 (hb.2.trans NonGaussian.Threshold.betaChi_le_critical)]
    exact XY.plus_pure hb.1.le
  have hpure : PureState (data (XY.freeState β)) :=
    ((Rim.spatial hp (XY.freeState_gibbs β)).decouples
      (Equator.Plane.Weight.free_pair (XY.freeState_free hb.1.le))).pure
  obtain ⟨c,_,_,hp⟩ := hpure F G hdecomp
  have hentry {s : Finset Bit} (x y : Row s) :
      vacuumFunctional A (digit β s (Matrix.single x y 1)) =
        (c:ℂ)*vacuumFunctional (1:Op) (digit β s (Matrix.single x y 1)) := by
    rw [vacuumFunctional_apply (1:Op),one_apply_eq_self,vacuum_entry_forward β x y]
    simpa only [F,operatorNet_density,Complex.ofReal_mul] using hp s x y
  have htest (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ) :
      vacuumFunctional A (digit β s X) = (c:ℂ)*vacuumFunctional (1:Op) (digit β s X) := by
    rw [digit_sum]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hentry]
    ring
  have he :
      (fun w : Whole β => inner ℂ Ω (A w)) = fun w => (c:ℂ)*inner ℂ Ω w := by
    refine Continuous.ext_on (digit_dense β) ((innerSL ℂ Ω).continuous.comp A.continuous)
      (continuous_const.mul (innerSL ℂ Ω).continuous) ?_
    rintro w ⟨s,X,rfl⟩
    simpa only [vacuumFunctional_apply,one_apply_eq_self] using htest s X
  have hΩ : A Ω = (c:ℂ) • Ω := by
    apply ext_inner_right ℂ
    intro w
    rw [hA.inner_left_eq_inner_right,inner_smul_left (𝕜 := ℂ) Ω w (c:ℂ),Complex.conj_ofReal]
    exact congrFun he w
  refine ⟨(c:ℂ),DFunLike.coe_injective (Continuous.ext_on (digit_dense β)
    A.continuous ((c:ℂ) • (1:Op)).continuous ?_)⟩
  rintro w ⟨s,X,rfl⟩
  change A (digit β s X Ω) = (c:ℂ) • digit β s X Ω
  rw [← mul_apply_eq_comp,(hcomm s X).eq,mul_apply_eq_comp,hΩ,map_smul]

theorem scalar
    (A : Whole β →L[ℂ] Whole β)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit β s X)) :
    ∃ c : ℂ, A = c • 1 := by
  let S : Set (Whole β →L[ℂ] Whole β) := {T | ∃ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ),
    T = digit β s X}
  have hS : Set.MapsTo star S S := by
    rintro _ ⟨s,X,rfl⟩
    exact ⟨s,star X,(digit_star β s X).symm⟩
  refine scalar_reduction hS (fun B hB hBc hc => ?_) A ?_
  · exact scalar_of_positive β B hB hBc (fun s X => hc _ ⟨s,X,rfl⟩)
  · rintro _ ⟨s,X,rfl⟩
    exact hcomm s X

/-- Bounded finite digit approximants for a prescribed finite list of vectors. -/
theorem dense (Y : Op) {K : ℝ} (hk : ‖Y‖ < K)
    (w : Finset (Whole β)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      ‖M‖ ≤ K ∧ ∀ z ∈ w, ‖digit β s M z - Y z‖ ≤ ε := by
  have hY : Y ∈ (digits β : Set Op).centralizer.centralizer := by
    apply Set.mem_centralizer_iff.mpr
    intro A hA
    obtain ⟨c, rfl⟩ := scalar β A (fun s M =>
      (Set.mem_centralizer_iff.mp hA _ (show digit β s M ∈ digits β from ⟨s, M, rfl⟩)).symm)
    ext x : 1
    exact (map_smul Y c x).symm
  obtain ⟨_, ⟨s, M, rfl⟩, h, he⟩ := complex_bounded (digits β) Y hY hk w hε
  rw [digit_isometric] at h
  exact ⟨s, M, h, he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
