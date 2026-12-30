module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Action

/-! At order zero the unipotent corrections disappear. For a
mixed family of energies the only scale factor in the ordinary
grid limit is the sum of the individual energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Module MvPowerSeries Finset Filter MeasureTheory
open Selection.Return.Local
open LocalTest (regular)
open Smooth (Label Region Available kernel gridRead sites totalEnergy)
open Response (letterIntegral joint_residue siteRow siteRow_separated)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

def letter (P : Label s) : regular v.fixed := term 0 (P.frame.synth P.vector)

theorem expansion (P : Label s) :
    letter P = ∑ i, constantCoeff (P.vector i) • term 0 (P.frame.column i) := by
  simp only [letter,Band.Frame.synth_apply,map_sum,term_smul,Finsupp.antidiagonal_zero,
    sum_singleton,coeff_zero_eq_constantCoeff_apply]

theorem leading (P : Label s) (n : ℕ) :
    term 0 (P.input n) = (b^P.energy)^n • letter P := by
  have he : constantCoeff.mapMatrix (P.frame.correction ^ n) = 1 := by
    rw [map_pow,P.frame.correction_zero,one_pow]
  have hv (i : Band.EnergyIndex v P.cutoff P.energy) :
      constantCoeff ((P.frame.correction ^ n).mulVec P.vector i) = constantCoeff (P.vector i) := by
    have hc (k : Band.EnergyIndex v P.cutoff P.energy) :
        constantCoeff ((P.frame.correction^n) i k) = if i = k then 1 else 0 :=
      (congrFun (congrFun he i) k).trans (Matrix.one_apply ..)
    simp [Matrix.mulVec,dotProduct,map_sum,map_mul,hc,ite_mul]
  change term 0 ((C ((b^P.energy)^n) : R) •
    P.frame.synth ((P.frame.correction ^ n).mulVec P.vector)) = _
  simp only [expansion,Band.Frame.synth_apply,term_smul,Finsupp.antidiagonal_zero,
    sum_singleton,coeff_zero_eq_constantCoeff_apply,constantCoeff_C,map_sum,hv]

theorem weight (F : Fin q → regular v.fixed) (x : Fin q → Site) (c : Fin q → ℝ) :
    letterIntegral v (fun i => c i • F i) x = (∏ i, c i) * letterIntegral v F x := by
  rw [letterIntegral,letterIntegral,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (S (x i) (F i)).val)] with ω h
  simp only [map_smul,Submodule.coe_smul_of_tower,h,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]

theorem grid (P : Fin q → Label s) (n : ℕ) (x : Smooth.Mesh q) :
    gridRead a M (residue a.drift M a.experiment.zero).toLinearMap P n x =
      (b^totalEnergy P)^n * letterIntegral v (fun i => letter (P i)) (sites x) := by
  change τ (Product.joint a M _ _) = _
  rw [joint_residue]
  simp only [Smooth.batch,leading,weight,prod_pow,totalEnergy,
    Real.rpow_sum_of_pos (Nat.cast_pos.mpr (width_pos m))]

theorem lattice (h : Available s) (P : Fin q → Label s) {x : Fin q → Site}
    (hx : Function.Injective x) :
    Tendsto (fun n => (b^totalEnergy P)^n * letterIntegral v (fun i => letter (P i))
      (fun i => (width m)^n • x i)) atTop (𝓝 (τ (kernel a M P (siteRow x)))) := by
  refine (Smooth.kernel_tendsto a M h P (residue a.drift M a.experiment.zero).toLinearMap
    (siteRow_separated hx)).congr fun n => ?_
  have he : siteRow x = Smooth.Grid.point (width m) n ((width m)^n • Function.uncurry x) := by
    have h₀ := Smooth.Grid.point_dilate_add (width_pos m) 0 n (Function.uncurry x)
    rw [zero_add] at h₀
    rw [h₀]
    funext j
    simp [siteRow,Smooth.Grid.point,Function.uncurry]
  rw [he,Smooth.Grid.snap_point (width_pos m),grid]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
