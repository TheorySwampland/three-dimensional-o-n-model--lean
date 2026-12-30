module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Displacement
import Mathlib.Tactic.FinCases

/-! The transfer to a turned lattice plane intertwines simultaneous
horizontal shifts of the observable and of the physical rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Plane (place)
open Equator.Plane.Bridge (Config place_zero)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole family)
open Axis.Dilation
open Axis.Purity (carry carry_ae back_preserving)
open Planar.Recovery.Plane.Cone (spatial_ae)
open Planar.Recovery.Plane.Cone.Position (transport ride offset)
open UniqueCFT.Entropy
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (borel borel_zero)
open Thermal.Exclusion.Detection.Positive.Cross (Space)
open Thermal.Exclusion.Wall (vacuum)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

open Stiffness.Markov (reindex condExp_reindex)
open Selection.Network.Eliminate.Origin.Outside (turn turn_symm_apply)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide

def row (d : Site) : Space →ₗᵢ[ℝ] Space :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Thermal.Bond.shift_preserves NonGaussian.Threshold.free_at_chi d)

theorem row_ae (d : Site) (x : Space) :
    ⇑(row d x) =ᵐ[vacuum] ⇑x ∘ StatisticalMechanics.shift d :=
  Lp.coeFn_compMeasurePreserving _ _

theorem borel_shift {X : Observable} (hX : IsBoundedObservable X) (n : ℕ)
    {d : Site} (hd : d 2 = 0) : borel n (slide d X) = row d (borel n X) := by
  let S := Equiv.addLeft d
  let F : Config → ℝ := X ∘ reindex (Positive.Transfer.move n).symm
  have hs : MeasurePreserving (reindex (N := 2) S) vacuum vacuum :=
    Thermal.Bond.shift_preserves NonGaussian.Threshold.free_at_chi d
  have hp (x : Site) : S x ∈ Positive.Transfer.plane 0 ↔ x ∈ Positive.Transfer.plane 0 := by
    change (d+x) 2 = (↑(0:ℕ):ℤ) ↔ x 2 = (↑(0:ℕ):ℤ)
    rw [Pi.add_apply,hd,zero_add]
  have hi : Integrable F vacuum := (Positive.Cross.backward n).integrable_comp_of_integrable
    (hX.integrable Positive.Transfer.law)
  have he : slide d X ∘ reindex (Positive.Transfer.move n).symm =
      fun σ => F (reindex S σ) := by
    funext σ
    refine congrArg X (funext fun z => congrArg σ ?_)
    change -Pi.single 2 (n:ℤ) + (d+z) = d + (-Pi.single 2 (n:ℤ) + z)
    rw [add_left_comm]
  apply Lp.ext
  have h₀ := borel_zero (X := slide d X) (hX.translate d) n
  rw [he] at h₀
  exact (h₀.trans (condExp_reindex S hs hp hi)).trans
    ((row_ae d _).trans (hs.quasiMeasurePreserving.ae_eq_comp (borel_zero hX n))).symm

def wall (d : Sweep.Site) : Site := ![d 1,d 0,0]

theorem wall_zero (d : Sweep.Site) : wall d 2 = 0 := rfl

theorem carry_shift (d : Sweep.Site) (x : Whole ν) :
    carry hν (transport hν d x) = row (wall d) (carry hν x) := by
  have hS := Thermal.Bond.shift_preserves NonGaussian.Threshold.free_at_chi (wall d)
  apply Lp.ext
  refine (carry_ae hν _).trans (((row_ae _ _).trans
    (hS.quasiMeasurePreserving.ae_eq_comp (carry_ae hν x))).trans ?_).symm
  filter_upwards [(back_preserving hν).quasiMeasurePreserving.ae
    (spatial_ae hν (place d) (place_zero d) x)] with σ hσ
  refine Eq.trans ?_ (congrArg Complex.re hσ).symm
  apply congrArg Complex.re
  apply congrArg (⇑x.val)
  funext z
  change σ (wall d + (turn 0).symm z) = σ ((turn 0).symm (place d+z))
  apply congrArg σ
  funext i
  fin_cases i <;> simp [wall,turn_symm_apply,place] <;> rfl

theorem real_transport (d : Sweep.Site) (x : Whole ν) :
    (Reality.whole ν).act (transport hν d x) = transport hν d ((Reality.whole ν).act x) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := (Thermal.Bond.shift_preserves hν (place d)).quasiMeasurePreserving
  refine (Reality.square_ae ν.toMeasure (transport hν d x).val).trans
    ((spatial_ae hν (place d) (place_zero d) x).fun_comp (starRingEnd ℂ) |>.trans ?_)
  exact ((spatial_ae hν (place d) (place_zero d) ((Reality.whole ν).act x)).trans
    (hp.ae_eq_comp (Reality.square_ae ν.toMeasure x.val))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift
end
