module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.State

/-! At fixed mesh, the finite field vectors realize the matrix
elements of the upper exponential against every vacuum plane vector.
The result also applies to a different test vector at each spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory Critical StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row hit measurable_hit)
open Equator.Loop.Time.Light
open QFTInfra.Foundation (Point)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config} {s : Finset Bit} (z : Collision.UnitFn) (a : Spacing)
    {H : Point 2 → ℝ}

theorem input_mem (ν : ProbabilityMeasure Config) (hH : HasCompactSupport H) :
    MemLp (fun σ => Real.exp (source z a H σ)) 2 ν.toMeasure := by
  have hc := (continuous_source z a hH).rexp
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M (.of_forall fun σ => hm σ trivial)

def input (ν : ProbabilityMeasure Config) (hH : HasCompactSupport H) : Lp ℂ 2 ν.toMeasure :=
  (input_mem z a ν hH).ofReal.toLp _

theorem input_ae (ν : ProbabilityMeasure Config) (hH : HasCompactSupport H) :
    ⇑(input z a ν hH) =ᵐ[ν.toMeasure] fun σ => (Real.exp (source z a H σ) : ℂ) :=
  (input_mem z a ν hH).ofReal.coeFn_toLp

theorem input_atom (ν : ProbabilityMeasure Config) (hH : HasCompactSupport H) (x : Row s) :
    ⟪(Plane.atom ν x).val,input z a ν hH⟫ =
      ((∫ σ in hit x, Real.exp (source z a H σ) ∂ν.toMeasure : ℝ) : ℂ) := by
  rw [L2.inner_def,← integral_indicator (measurable_hit x)]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := ν.toMeasure)
    (f := (hit x).indicator (fun σ => Real.exp (source z a H σ))))
  refine integral_congr_ae ?_
  filter_upwards [input_ae z a ν hH,Plane.atom_ae ν x] with σ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply]
  by_cases hx : σ ∈ hit x <;> simp [hx]

theorem row (hν : IsFreeBoundaryState betaChi ν) (hH : HasCompactSupport H)
    (i : ℕ) (x : Plane.Whole ν) :
    Tendsto (fun p => ⟪Plane.restrict ν p x,Lattice.wave z a H p⟫) (mesh (pure i))
      (𝓝 (⟪x.val,input z a ν hH⟫ / (normalizer z a ν H : ℂ))) := by
  refine whole_test hν (Lattice.wave_norm z a H) _ _ (fun y => ?_) x
  rw [input_atom,← Complex.ofReal_div]
  exact Lattice.atom_row z a hν hH i y

theorem rows (hν : IsFreeBoundaryState betaChi ν) (hH : HasCompactSupport H)
    (a : ℕ → Spacing) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (x : Ultra.sections (Plane.family ν)) {b : ℂ}
    (h : Tendsto (fun i => ⟪(x.val i).val,input z (a i) ν hH⟫ /
      (normalizer z (a i) ν H : ℂ)) U (𝓝 b)) :
    ⟪Ultra.vector V (Plane.push ν x),Ultra.vector V (Quantum.state fun i => Mesh.sample z (a i) H)⟫ = b := by
  apply tendsto_nhds_unique (Ultra.inner_vector V _ _)
  exact (Plane.assemble h (f := fun i p => ⟪Plane.restrict ν p (x.val i),Lattice.wave z (a i) H p⟫)
    fun i => row z (a i) hν hH i _).mono_left hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
