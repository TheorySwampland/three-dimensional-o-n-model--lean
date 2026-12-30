module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Definition
import Mathlib.Tactic.Ring

/-! A unitary rescaling the spacetime translations and open regions also
rescales heat and open regions on the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial
open Critical StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (Hilbert nested_le origin localNet)
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (develop develop_image_preimage isOpen_develop)
open scoped Topology InnerProductSpace ContDiff

theorem maps_ground {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {V : Motion E} {q : ℝ} {N : Set ℂ → VonNeumannAlgebra E}
    (hn : ∀ D, IsOpen D → planeNet G.net D = N D) (hq : 0 < q)
    (hm : ∀ O, IsOpen O → conjugate V (G.net.alg O) =
      G.net.alg ((fun p : UniqueCFT.Geometry.Wedge.Point => q • p) '' O)) :
    Maps N V q := by
  intro D hd X hX
  let f : ℂ → ℂ := fun z => q • z
  have hi : Function.Injective f := fun a b h => by
    have e := congrArg (fun x : ℂ => q⁻¹ • x) h
    simpa only [f,inv_smul_smul₀ hq.ne'] using e
  have ho : IsOpen (f '' D) := isOpenMap_smul₀ hq.ne' D hd
  have he := develop_image_preimage hq.ne' (f '' D)
  rw [Set.preimage_image_eq D hi] at he
  rw [← hn D hd,planeNet_open _ hd] at hX
  change V.conjStarAlgEquiv X ∈ N (f '' D)
  rw [← hn _ ho,planeNet_open _ ho,← he,← hm _ (isOpen_develop hd)]
  exact mem_conjugate.mpr (by rw [StarAlgEquiv.symm_apply_apply]; exact hX)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)


local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "T" => Recovery.Plane.Cone.Physical.translation hν hW ht
local notation "P" => Lower.Surface.clockAxis hν (nested_le U hW) ht

theorem heat_ground {V : Motion H} {q : ℝ} (hq : 0 < q)
    (hs : ∀ p v, V ((T).op p v) = (T).op (q • p) (V v)) :
    HeatScale (fun a : ℝ => Light.Plane.time hν (nested_le U hW) ht ((a:ℂ)*Complex.I)) V q := by
  intro a ha
  refine ContinuousLinearMap.ext fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have he (s : ℝ) (y : H) : V ((P).act s y) = (P).act (((q*s : ℝ):ℂ)) (V y) := by
    rw [plane_continues hν hW ht,plane_continues hν hW ht,
      Axis.Dilation.along_apply,Axis.Dilation.along_apply,hs,smul_smul]
  have h := Axis.Dilation.axis_rescale (A := P) V.toContinuousLinearEquiv.toContinuousLinearMap
    (fun y => (V.norm_map y).le) hq he (z := (a:ℂ)*Complex.I) (by simpa using ha) (V.symm x)
  change V ((P).act ((a:ℂ)*Complex.I) (V.symm x)) =
    (P).act ((q:ℂ)*((a:ℂ)*Complex.I)) (V (V.symm x)) at h
  rw [V.apply_symm_apply,← mul_assoc,← Complex.ofReal_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
