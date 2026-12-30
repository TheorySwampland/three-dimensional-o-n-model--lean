module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Span
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! An exterior dipole preserves every internal spin symmetry of the moving samples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}

open Uniqueness.Rank.Radial
open Heat.Component (test)
open Dose.Leg.Insert (neutral)

private theorem rotate_test (U : Spin.Frame) (t : ℝ) {n : ℕ} (j : Spin.Color n)
    (z : Fin n → Site) (σ : SpinConfiguration 2) :
    test t j z (rotate U.symm σ) = ∑ k, Spin.coefficient U j k * test t k z σ := by
  have he (u : SpinSpace 2) (i : Fin (2:ℕ+)) :
      t * (U.symm u) i = ∑ k, (U (EuclideanSpace.single i 1)) k * (t * u k) := by
    have h := U.symm.inner_map_eq_flip u (EuclideanSpace.single i 1)
    rw [real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul] at h
    rw [h]
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  change (∏ i, t * (U.symm (σ (z i)).val) (j i)) = _
  trans ∏ i, ∑ k : Fin 2, (U (EuclideanSpace.single (j i) 1)) k * (t * (σ (z i)).val k)
  · exact Finset.prod_congr rfl fun i _ => he _ _
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

private theorem rotate_response {β : ℝ} {ν : Collision.State} (hν : Row β ν)
    (U : Spin.Frame) (a b : Site) (N : ℝ) {X : Observable} (hX : Continuous X) :
    response ν a b N X = response ν a b N (X ∘ rotate U.symm) := by
  have hu : MeasurePreserving (rotate U.symm) ν.toMeasure ν.toMeasure :=
    ⟨(rotateConfig U.symm).measurable,congrArg ProbabilityMeasure.toMeasure
      (rotate_free U.symm hν.free)⟩
  have hi {Y : Observable} (hY : Continuous Y) :
      (∫ σ, Y σ ∂ν.toMeasure) = ∫ σ, Y (rotate U.symm σ) ∂ν.toMeasure := by
    rw [← integral_map hu.aemeasurable hY.aestronglyMeasurable,hu.map_eq]
  have hp (σ) : Heat.cosine (dipole a b) (rotate U.symm σ) = Heat.cosine (dipole a b) σ := by
    have he (τ : SpinConfiguration 2) :
        Heat.cosine (dipole a b) τ = ⟪(τ a).val,(τ b).val⟫_ℝ := by rw [XY.inner_eq]; rfl
    rw [he,he]
    exact U.symm.inner_map_map _ _
  rw [response,response,outer,outer,
    hi (Y := fun σ => X σ * Heat.cosine (dipole a b) σ)
      (hX.mul (Heat.cosine (dipole a b)).continuous),hi hX]
  simp only [hp,Function.comp_apply]

variable {a b : ℕ → Site} {N : ℕ → ℝ}
    (hl : AtCentre m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    (hx : m.Limit r (fun i => response (m.law i) (a i) (b i) (N i)) x)

include hl hx

theorem invariant (w : Word) : Spin.Invariant
    (fun j => ⟪x,vector (magneticExtension r.K) Δ (Spin.recolor w j)⟫_ℝ) := by
  intro U j
  let X i k := test (m.unit r i) k (m.round w i)
  let l i := response (m.law i) (a i) (b i) (N i)
  have ht (k) : Tendsto (fun i => l i (X i k)) atTop
      (𝓝 ⟪x,vector (magneticExtension r.K) Δ (Spin.recolor w k)⟫_ℝ) :=
    hx (Spin.recolor w k) (m.round w) (m.tracks_round w)
  have hc (i) (k) : Continuous (X i k) := m.continuous_sample r (Spin.recolor w k) (m.round w) i
  refine tendsto_nhds_unique (ht j)
    ((tendsto_finsetSum Finset.univ fun k _ => (ht k).const_mul (Spin.coefficient U j k)).congr' ?_)
  filter_upwards [hl.reader] with i hi
  have he : X i j ∘ rotate U.symm = fun σ => ∑ k, Spin.coefficient U j k * X i k σ :=
    funext fun σ => rotate_test U _ _ _ σ
  exact ((rotate_response (m.rows i) U _ _ _ (hc i j)).trans
    ((congrArg (l i) he).trans (hi.sum Finset.univ _ (hc i)))).symm

include hd in
theorem neutral_limit : x ∈ neutral r.K Δ := by
  have h (K : Kernel 2) (hK : K = Reheat.componentKernel Q) (hc : Conformal K Δ)
      (v : Magnetic K Δ)
      (hv : ∀ w, Spin.Invariant (fun j =>
        ⟪v,vector (magneticExtension K) Δ (Spin.recolor w j)⟫_ℝ)) : v ∈ neutral K Δ := by
    subst K
    exact Infrared.Moving.Symmetry.neutral_of_spin m.raw ⟨_,_,_,m.realized⟩ m.hs
      r.lower r.upper hc hv
  exact h _ hd.kernel r.conformal x (m.invariant r hl hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
