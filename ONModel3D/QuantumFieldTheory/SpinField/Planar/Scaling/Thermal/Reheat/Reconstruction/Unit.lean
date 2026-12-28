module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Component
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import UniqueCFT.Field.TwoPointGeometry

/-! The component unit has the identity matrix as two-point coefficient.
Similarity covariance suffices to move the measured axial pair to any
separated pair. In particular this step does not need inversion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord Analytic Similar)
open Critical.Rotation (probes probes_bump)
open Length (Band)
open QFTInfra.WightmanAxiom
open NonGaussian

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Reconstruction

private theorem pair_of_axis (hc : Similar K Δ)
    (hu : K 2 ![0, 0] ![0, Pi.single 0 1] = 1) {x y : Point 2} (hxy : x ≠ y) :
    K 2 ![0, 0] ![x, y] = powerKernel Δ x y := by
  let e : Point 2 := Pi.single 0 1
  have hr : Critical.Interaction.radius e = 1 := by
    norm_num [Critical.Interaction.radius, e, Pi.single_apply, Fin.sum_univ_succ]
  have he : (0 : Point 2) ≠ e := by
    intro h
    have h' := congrFun h 0
    simp [e] at h'
  have hn := sub_ne_zero.mpr hxy.symm
  obtain ⟨A, hA, hv⟩ := UniqueCFT.exists_orthogonal_direction (u := e) hr hn
  have ha := (hc 2 ![0, 0] ![0, e] (Matrix.injective_pair_iff_ne.mpr he))
    A x (Critical.Interaction.radius (y - x)) hA (UniqueCFT.radius_pos_of_ne _ hn)
  have hp : (fun i => Critical.Interaction.radius (y - x) • A.mulVec (![0, e] i) + x) =
      ![x, y] := by
    change Critical.Interaction.radius (y - x) • A.mulVec e = y - x at hv
    funext i
    fin_cases i <;> simp [hv]
  have hrad : Critical.Interaction.radius (y - x) = Critical.Interaction.radius (x - y) := by
    rw [← neg_sub x y]
    simp only [Pi.neg_apply, neg_sq, Critical.Interaction.radius]
  change K 2 ![0, 0] ![0, e] = 1 at hu
  rw [hp,hrad] at ha
  change K 2 ![0,0] ![x,y] =
    (radius (x-y)) ^ (-(2:ℝ) * Δ) * K 2 ![0,0] ![0,e] at ha
  exact ha.trans ((congrArg ((radius (x-y)) ^ (-(2:ℝ) * Δ) * ·) hu).trans (mul_one _))

theorem axis_pair (hm : RepresentsMoments (P.map (fun ω => Real.sqrt 2 • ω)) M)
    (hk : RepresentsSeparated M K) {X : Point 2} (hx : X ≠ 0) :
    K 2 ![0,0] ![0,X] = kernel P X := by
  let x : Config 2 2 := ![0,X]
  have hi : Function.Injective x := Matrix.injective_pair_iff_ne.mpr hx.symm
  have ht := FirstZero.Ball.word_limit hm hk ![0,0] hi
    (F := probes x) Critical.Rotation.radius_tendsto (probes_bump x)
  have he : (![0,0] : Fin 2 → Fin 2) = fun _ => 0 := by funext i; fin_cases i <;> rfl
  have hl : Tendsto (fun j => RealWord P (fun _ => 0) (probes x j)) atTop
      (nhds (K 2 ![0,0] x / 2)) := by
    refine (ht.div_const 2).congr fun j => ?_
    simp only [RealWord,he,mixedMoment_map_smul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  change K 2 ![0,0] x = 2 * limUnder atTop (fun j => RealWord P (fun _ => 0) (probes x j))
  rw [hl.limUnder_eq]
  ring

theorem unit (h : Realization S b a z P) (hS : IsRawField S)
    (hm : RepresentsMoments (P.map (fun ω => Real.sqrt 2 • ω)) M)
    (hk : RepresentsSeparated M K) (hs : Similar K Δ) : UnitTwoPoint K Δ := by
  have hx : (Pi.single 0 1 : Point 2) ≠ 0 := fun he =>
    one_ne_zero (by simpa using congrFun he 0 : (1:ℝ) = 0)
  have hu := (axis_pair hm hk hx).trans (h.axis_one hS)
  intro i j x y hxy
  rw [kernel_pair (h.regularLaw hS) (h.orthogonal hS) hm hk i j hxy,
    pair_of_axis hs hu hxy]
  rfl

end Reconstruction

theorem family_kernel (hS : IsRawField S) (h : P ∈ family S) (hs : Scales P Δ) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) (K : Kernel 2),
      Reconstructs (P.map (fun ω => Real.sqrt 2 • ω)) M W ∧ RepresentsSeparated M K ∧
      Analytic K ∧ Similar K Δ ∧ UnitTwoPoint K Δ := by
  obtain ⟨b,a,z,h⟩ := h
  obtain ⟨M,W,K,hr,hk,ha,hd⟩ := h.component hS hs
  exact ⟨M,W,K,hr,hk,ha,hd,Reconstruction.unit h hS hr.1 hk hd⟩

theorem family_nonGaussian (hS : IsRawField S) (ht : Current.BoundedTwist)
    (h : P ∈ family S) : HasNonGaussianMarginal P := by
  obtain ⟨b,a,z,h⟩ := h
  exact marginal_of_fourth_ne (h.nondegenerate hS) (h.negative_plateau hS ht).ne

theorem family_interacting (hS : IsRawField S) (ht : Current.BoundedTwist)
    (h : P ∈ family S) (hr : Reconstructs (P.map (fun ω => Real.sqrt 2 • ω)) M W) :
    HasNonzeroTruncatedFourPoint W ∧ HasNonzeroTwoPoint (N := 2) W := by
  refine Wick.of_component_negative hr.1 hr.2.2.1 hr.2.2.2.1 ?_
  intro i f hf
  rw [fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (by positivity) (family_strict hS ht h _
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) i 1).trans norm_one) f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
