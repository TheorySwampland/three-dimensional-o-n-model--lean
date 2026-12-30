module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift

/-! Read a convergent sequence of real plane forecasts against bounded
magnetic functions on the given realization. -/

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

def re {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ

abbrev copy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ξ → Ω}
    (hg : MeasurePreserving g ρ μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ hg

omit [IsProbabilityMeasure ρ] in
theorem real_copy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ξ → Ω}
    (hg : MeasurePreserving g ρ μ) (x : Lp ℂ 2 μ) :
    re ρ (pull hg x) = copy hg (re μ x) := by
  refine Lp.ext ((Complex.reCLM.coeFn_compLpL _).trans ?_)
  refine Filter.EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving _ hg).trans
    (hg.quasiMeasurePreserving.ae_eq_comp (Complex.reCLM.coeFn_compLpL x))).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving x hg] with ξ hξ
  exact congrArg Complex.re hξ

theorem restore_carry (x : Whole ν) :
    restore hν (carry hν x) = re ν.toMeasure x.val := by
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ (swapped hν)).trans
    ((swapped hν).quasiMeasurePreserving.ae_eq_comp (carry_ae hν x))).trans ?_
  refine Filter.EventuallyEq.trans (.of_forall fun σ => ?_)
    (Complex.reCLM.coeFn_compLpL x.val).symm
  apply congrArg (fun τ => (x.val τ).re)
  funext i
  change σ ((turn 0) ((turn 0).symm i)) = σ i
  rw [Equiv.apply_symm_apply]

omit [IsProbabilityMeasure ρ] in
theorem square_limit {P : ℕ → Ξ → ℝ} {p : Ξ → ℝ} (h : Square ρ P p) :
    Tendsto (fun i => (h.varying i).toLp (P i)) atTop (𝓝 (h.fixed.toLp p)) := by
  have he := h.limit.sqrt
  rw [Real.sqrt_zero] at he
  refine tendsto_iff_dist_tendsto_zero.mpr (he.congr fun i => ?_)
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg ((h.varying i).toLp (P i) - h.fixed.toLp p)),
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub ((h.varying i).toLp (P i)) (h.fixed.toLp p),
    (h.varying i).coeFn_toLp,h.fixed.coeFn_toLp] with ξ h₁ h₂ h₃
  rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,h₃,sq]

def Follows (ν : ProbabilityMeasure Lattice)
    (Q : FieldLaw 2) (U : Ultrafilter ℕ) (π : ℕ → Ξ → Lattice)
    (X : Ξ → Field 2) (ρ : Measure Ξ) (Y : ℕ → Lp ℝ 2 ν.toMeasure) (x : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∀ (hm : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hf : MeasurePreserving X ρ Q.toMeasure),
    Tendsto (fun i => copy (hm i) (Y i)) U (𝓝 (copy hf x))

variable {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (r : Realization ρ ν.toMeasure Q π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hu hν hS ha hl hn in
theorem transfer {Y : ℕ → Space} {x : Planar.Recovery.Plane.space Q}
    (h : Tendsto (fun i => dist (carry hν ((lattice r x).val i)) (Y i)) U (𝓝 0)) :
    Follows ν Q U π X ρ (fun i => restore hν (Y i)) (re Q.toMeasure x.val) := by
  intro hm hf
  have ht := ((re ρ).continuous.tendsto _).comp
    ((lattice_limit r hν hS ha hl hn x).mono_left hu)
  rw [real_copy] at ht
  refine ht.congr_dist (h.congr fun i => ?_)
  change dist _ _ = dist (re ρ (pull (r.mesh i) ((lattice r x).val i).val))
    (copy (r.mesh i) (restore hν (Y i)))
  rw [real_copy,← restore_carry hν,(copy (r.mesh i)).isometry.dist_eq,(restore hν).isometry.dist_eq]

omit [IsProbabilityMeasure ρ] in
private theorem paired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ξ → Ω}
    (hg : MeasurePreserving g ρ μ) (z : Lp ℝ 2 μ) {H : Ω → ℝ} (hh : Measurable H)
    (hi : MemLp (H ∘ g) 2 ρ) :
    ⟪copy hg z,hi.toLp _⟫_ℝ = ∫ ω, z ω * H ω ∂μ := by
  have hm : AEStronglyMeasurable (fun ω => z ω * H ω) (ρ.map g) := by
    rw [hg.map_eq]
    exact (Lp.aestronglyMeasurable _).mul hh.aestronglyMeasurable
  have hv := integral_map hg.aemeasurable hm
  rw [hg.map_eq] at hv
  rw [L2.inner_def,hv]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving z hg,hi.coeFn_toLp] with ξ he he'
  rw [Real.inner_apply,he']
  exact congrArg (· * H (g ξ)) he

variable {F : ℕ → Lattice → Field 2}
    {Y : ℕ → Lp ℝ 2 ν.toMeasure} {x : Lp ℝ 2 Q.toMeasure}

include hu in
theorem Follows.test (h : Follows ν Q U π X ρ Y x) (hr : Realization ρ ν.toMeasure Q π X F)
    {D : Set (QFTInfra.Foundation.Point 2)} {G : Field 2 → ℝ} (hg : Cylinder D G) :
    Tendsto (fun i => ∫ σ, Y i σ * G (F i σ) ∂ν.toMeasure) U
      (𝓝 (∫ ω, x ω * G ω ∂Q.toMeasure)) := by
  have hd := hr.square hg
  have h₁ := (h hr.mesh hr.field).inner (𝕜 := ℝ) ((square_limit hd).mono_left hu)
  rw [paired hr.field x hg.continuous.measurable hd.fixed] at h₁
  exact h₁.congr fun i => paired (hr.mesh i) (Y i) (hg.continuous.measurable.comp
    (hr.measurable i)) (hd.varying i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed
end
