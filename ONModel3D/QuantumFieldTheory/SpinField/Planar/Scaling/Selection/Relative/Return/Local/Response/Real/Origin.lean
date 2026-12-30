module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation

/-! The neutral kernel at the origin of the stationary algebra is a
scalar limit of ordinary letter products on the unmodified grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest average)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Module MvPowerSeries Finset Filter MeasureTheory
open LocalTest (regular blend)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

open Smooth (neutral gridRead Available kernel sites separated Region)
variable {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

/-- The real neutral correlation. -/
def neutralKernel (I : Fin q → Fin r) (x : Region q) : ℝ :=
  τ (kernel a M (fun i => neutral p w (I i)) x)

theorem leading_neutral (n : ℕ) (j : Fin r) :
    term 0 ((neutral p w j).input n) = (b^n)^3 • p.ordinary w j := by
  let W := Band.ofLow z
  let u := fun i => p.row i (w.centered j)
  have he : constantCoeff.mapMatrix (W.correction ^ n) = 1 := by
    rw [map_pow,W.correction_zero,one_pow]
  have hv (i : Band.EnergyIndex v 3 3) :
      constantCoeff ((W.correction ^ n).mulVec u i) = constantCoeff (u i) := by
    have hc (k : Band.EnergyIndex v 3 3) :
        constantCoeff ((W.correction^n) i k) = if i = k then 1 else 0 :=
      (congrFun (congrFun he i) k).trans (Matrix.one_apply ..)
    simp [Matrix.mulVec,dotProduct,map_sum,map_mul,hc,ite_mul]
  change term 0 ((C ((b^(3:ℝ))^n) : R) • W.synth ((W.correction ^ n).mulVec u)) = _
  simp only [Band.Frame.synth_apply,term_smul,Finsupp.antidiagonal_zero,sum_singleton,
    coeff_zero_eq_constantCoeff_apply,constantCoeff_C,map_sum,hv,Real.rpow_ofNat]
  rw [pow_right_comm b 3 n]
  rfl

theorem neutral_grid (I : Fin q → Fin r) (n : ℕ) (x : Smooth.Mesh q) :
    gridRead a M (residue a.drift M a.experiment.zero).toLinearMap (fun i => neutral p w (I i)) n x =
      (b^n)^(3*q) * letterIntegral v (fun i => p.ordinary w (I i)) (sites x) := by
  change τ (Product.joint a M _ _) = _
  rw [joint_residue]
  simp only [Smooth.batch,leading_neutral,letter_smul,pow_mul]

theorem neutral_grid_limit (h : Available s) (I : Fin q → Fin r) {x : Region q}
    (hx : x ∈ separated q) :
    Tendsto (fun n => (b^n)^(3*q) * letterIntegral v (fun i => p.ordinary w (I i))
      (sites (Smooth.Grid.snap (width m) n x))) atTop (𝓝 (neutralKernel a M p w I x)) :=
  (Smooth.kernel_tendsto a M h (fun i => neutral p w (I i)) (residue a.drift M a.experiment.zero).toLinearMap hx).congr
    (fun n => neutral_grid a M p w I n _)

/-- Integer coordinates in the separated configuration space. -/
def siteRow (x : Fin q → Site) : Region q := fun i => (x i.1 i.2:ℝ)

theorem siteRow_separated {x : Fin q → Site} (hx : Function.Injective x) :
    siteRow x ∈ separated q := by
  intro i j hij
  apply hx
  funext k
  exact_mod_cast (show (x i k : ℝ) = x j k from congrFun hij k)

theorem ordinary_limit (h : Available s) (I : Fin q → Fin r) {x : Fin q → Site}
    (hx : Function.Injective x) :
    Tendsto (fun n => (b^n)^(3*q) * letterIntegral v (fun i => p.ordinary w (I i))
      (fun i => (width m)^n • x i)) atTop (𝓝 (neutralKernel a M p w I (siteRow x))) := by
  refine (neutral_grid_limit a M p w h I (siteRow_separated hx)).congr fun n => ?_
  have he : siteRow x = Smooth.Grid.point (width m) n ((width m)^n • Function.uncurry x) := by
    have h₀ := Smooth.Grid.point_dilate_add (width_pos m) 0 n (Function.uncurry x)
    rw [zero_add] at h₀
    rw [h₀]
    funext j
    simp [siteRow,Smooth.Grid.point,Function.uncurry]
  rw [he,Smooth.Grid.snap_point (width_pos m)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
