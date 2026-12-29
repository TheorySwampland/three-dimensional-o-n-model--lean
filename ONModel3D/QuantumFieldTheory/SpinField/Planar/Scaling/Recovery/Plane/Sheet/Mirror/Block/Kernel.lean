module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Entry

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Light.Plane (atom atom_ae)
open Light.Wave (restrictBits)
open Light.Edge.Coarse (act)
open scoped Topology Matrix.Norms.L2Operator

variable {x y : Row s} (B : Gate x y)

theorem factor_integral (hν : IsFreeBoundaryState betaChi ν) {u : Finset Bit} (a : Row u) :
    (∫ σ, (hit a).indicator (fun ω => (B.factor (reflection 0 0 ω) : ℂ)) σ ∂ν.toMeasure) =
      ((∫ σ in hit a, B.factor σ ∂ν.toMeasure : ℝ) : ℂ) := by
  let F := (hit a).indicator (fun ω => (B.factor ω : ℂ))
  have hf : Measurable F := (Complex.continuous_ofReal.measurable.comp
    B.continuous_factor.measurable).indicator (measurable_hit a)
  have he := integral_map (μ := ν.toMeasure) (reflection_preserving hν 0 0).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [(reflection_preserving hν 0 0).map_eq] at he
  rw [← integral_complex_ofReal,← integral_indicator (measurable_hit a)]
  change _ = ∫ σ, F σ ∂ν.toMeasure
  rw [he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [F]
  by_cases ha : σ ∈ hit a
  · rw [indicator_of_mem ha,indicator_of_mem ((mirror_hit _ _).mpr ha)]
  rw [indicator_of_notMem ha,indicator_of_notMem (mt (mirror_hit _ _).mp ha)]

variable {T : Whole ν →L[ℂ] Whole ν}

def Realizes (x y : Row s) (T : Whole ν →L[ℂ] Whole ν) : Prop :=
  ∀ (l : Filter ℕ) (v : Whole ν),
    Tendsto (fun p => ‖act s (Matrix.single x y 1) p (Light.Plane.restrict ν p v) -
      Light.Plane.restrict ν p (T v)‖) (Light.mesh l) (𝓝 0)

set_option maxHeartbeats 850000 in
theorem seed_entry (hν : IsFreeBoundaryState betaChi ν)
    (hT : Realizes x y T) (hd : Disjoint s t) (a b : Row (s ∪ t)) :
    ⟪atom ν a,T (atom ν b)⟫ = ⟪atom ν a,compress ν (push B (seed b))⟫ := by
  classical
  unfold Realizes at hT
  refine (single_entry (ν := ν) hν hd x y a b T hT).trans ?_
  change _ = ⟪atom ν a,project (vector ν (push B (seed b)))⟫
  rw [Time.project_inner,L2.inner_def]
  have he : (∫ σ, ⟪(atom ν a).val σ,vector ν (push B (seed b)) σ⟫ ∂ν.toMeasure) =
      ∫ σ, star ((seed a).val σ) * (push B (seed b)).val σ ∂ν.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [atom_ae ν a,vector_ae ν (push B (seed b))] with σ ha hb
    rw [ha,hb,RCLike.inner_apply',starRingEnd_apply]
    rfl
  rw [he]
  split
  · rename_i h
    have hh : alignedRows x y a b := h
    rw [B.local_entry hν hd hh,← factor_integral B hν a]
    exact integral_congr_ae (.of_forall fun σ =>
      ((seed_product B hd a b σ).trans (ite_eq_left hh)).symm)
  rename_i h
  have hh : ¬ alignedRows x y a b := h
  exact (integral_zero Config ℂ).symm.trans (integral_congr_ae (.of_forall fun σ =>
    ((seed_product B hd a b σ).trans (ite_eq_right hh)).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
