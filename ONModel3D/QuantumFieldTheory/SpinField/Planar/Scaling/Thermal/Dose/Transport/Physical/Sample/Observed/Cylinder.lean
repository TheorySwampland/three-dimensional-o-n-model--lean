module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass the spin invariance of the forecasts to the limiting law.
Only bounded cylinders are tested on the lattice. Products are
recovered by clipping on the limiting law itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Critical Critical.Interaction
open NonGaussian.Threshold (free_at_chi)
open Uniqueness.Rank.Radial.Spin (Frame Color)
open Stress.Fixed (IsScalarProbe)
open Stiffness.Markov (given reindex integral_mul_condExp stronglyMeasurable_of_dependsOn integrable_mul)
open CenterPlane (observed observed_le condExp_eq_of_tests)
open Positive.Transfer (plane)
open Positive.Cross (Space backward)
open Mixing (borel borel_ae)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)


open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (lattice insert pull lattice_limit)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Rigid.Special.Axis.Purity (carry carry_ae)
open Planar.Recovery.Separation.Transfer (Square)
open Planar.Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Foundation

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Lattice} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Lattice} {Q : FieldLaw 2}
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν)

open Stress.Fixed.Construction.WallGate.Thin.Law
  (trim continuous_trim trim_le trim_le_abs trim_eventually)
open Equator.Rigid.Special.Axis.MagneticNet (spin_product_memLp_eight)
open Planar.Recovery.Strong.Magnetic (Window)
open FirstZero (RegularLaw)
open scoped BoundedContinuousFunction ENNReal

variable {F : ℕ → Lattice → Field 2} {G H : Field 2 → ℝ}
    {Y : ℕ → Lp ℝ 2 ν.toMeasure} {x : Lp ℝ 2 Q.toMeasure} {m : ℕ}

structure Tested (Q : FieldLaw 2) (G : Field 2 → ℝ) : Prop where
  finite : ∀ n, Cylinder Set.univ (trim n ∘ G)
  square : MemLp G 2 Q.toMeasure

theorem tested (hQ : RegularLaw Q) (w : ℝ) {a : Fin m → SpinTest 2}
    (ha : ∀ i, HasCompactSupport ⇑(a i)) :
    Tested Q (fun ω => ∏ i, w * ω (a i)) := by
  constructor
  · intro n
    classical
    let b (i : Fin m) : Window Set.univ := ⟨a i,ha i,Set.subset_univ _⟩
    let s := Finset.univ.image b
    let p (i : Fin m) : ↥s := ⟨b i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let W := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : ↥s → ℝ => trim n (∏ i, w * y (p i)))
      ((continuous_trim n).comp (continuous_finsetProd _ fun i _ =>
        continuous_const.mul (continuous_apply (p i)))) n
      (fun y => (Real.norm_eq_abs _).trans_le (trim_le _ _))
    exact ⟨s,W,rfl⟩
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact ((spin_product_memLp_eight hQ a).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)).const_mul _

theorem Tested.remove (h : Tested Q G) (x : Lp ℝ 2 Q.toMeasure) :
    Tendsto (fun n => ∫ ω, x ω * trim n (G ω) ∂Q.toMeasure) atTop
      (𝓝 (∫ ω, x ω * G ω ∂Q.toMeasure)) := by
  have hi := (Lp.memLp x).integrable_mul h.square
  refine tendsto_integral_of_dominated_convergence (fun ω => |x ω * G ω|)
    (fun n => (Lp.aestronglyMeasurable _).mul
      ((continuous_trim n).comp_aestronglyMeasurable h.square.aestronglyMeasurable))
      hi.abs ?_ ?_
  · intro n
    exact .of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (trim_le_abs _ _) (abs_nonneg _)
  exact .of_forall fun ω => tendsto_const_nhds.congr'
    ((trim_eventually (G ω)).mono fun _ h' => congrArg (x ω * ·) h'.symm)

variable (hr : Realization ρ ν.toMeasure Q π X F)
    (h : Follows ν Q U π X ρ Y x) (hs : ∀ i, Scalar ν (Y i))

include hu hr h hs

theorem Follows.center : (∫ ω, x ω ∂Q.toMeasure) = 0 := by
  have hg : Cylinder Set.univ (fun _ => 1) :=
    ⟨∅,BoundedContinuousFunction.const _ 1,rfl⟩
  have hl := h.test hu hr hg
  simp only [mul_one,fun i => (hs i).center] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

include hν in
theorem Follows.invariant (B : Frame) (hg : Tested Q G) (hh : Tested Q H)
    (he : ∀ i σ, G (F i (rotateHomeo B σ)) = H (F i σ)) :
    (∫ ω, x ω * G ω ∂Q.toMeasure) = ∫ ω, x ω * H ω ∂Q.toMeasure := by
  have hr' : MeasurePreserving (rotateHomeo B) ν.toMeasure ν.toMeasure :=
    (NonGaussian.Mesh.input_of_free hν).symmetric B
  refine tendsto_nhds_unique (hg.remove x) ((hh.remove x).congr fun n => ?_)
  refine tendsto_nhds_unique (h.test hu hr (hh.finite n))
    ((h.test hu hr (hg.finite n)).congr fun i => ?_)
  rw [← hr'.integral_comp (rotateHomeo B).measurableEmbedding
    (fun σ => Y i σ * (trim n ∘ G) (F i σ))]
  refine integral_congr_ae ?_
  filter_upwards [(hs i).spin B] with σ hσ
  change Y i σ = Y i (rotateHomeo B σ) at hσ
  simp only [Function.comp_apply,he,hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed
end
