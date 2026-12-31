module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Operator
import Mathlib.Tactic.FinCases

/-! A real conditional reading on the complex plane. The two orientations
of the spatial coordinates differ by a turn about the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (reindex lower upper)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Recovery.Plane (face face_le)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded observe bounded_memLp)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside (turn turn_embedding V V_ae complex_toLp_ae turn_memLp)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (borel borel_zero)
open Thermal.Exclusion.Wall (vacuum)
open Axis.Purity (carry carry_ae back_preserving)
open Axis.Dilation.Reality (whole)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {X : Observable} (hX : IsBoundedObservable X) (p : ℕ)

def read (p : ℕ) (X : Observable) : Config → ℂ := Complex.ofReal ∘ X ∘ reindex (turn p)

include hX in
theorem measured : Measurable (read p X) :=
  Complex.measurable_ofReal.comp (hX.1.comp (turn_embedding p).measurable)

include hX in
theorem bounded : Bounded (read p X) := by
  obtain ⟨C,hC⟩ := hX.2
  refine ⟨C,fun σ => ?_⟩
  rw [read,Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
  exact hC _

include hX in
theorem future (hd : DependsOn X (lower 2 (p:ℤ))) :
    Measurable[observed 2 (upper 0 0)] (read p X) := by
  refine measurable_observed (measured hX p) fun σ τ h => congrArg Complex.ofReal (hd fun x hx => ?_)
  apply h (turn p x)
  change (0:ℤ) ≤ (p:ℤ) - x 2
  exact sub_nonneg.mpr hx

theorem observe_eq :
    V ν p X hX = observe ν (read p X) (measured hX p) (bounded hX p) := by
  unfold V Planar.Recovery.Plane.Sheet.Mirror.Time.observe
  refine congrArg (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto (Lp.ext ?_)
  exact (complex_toLp_ae (turn_memLp ν p hX)).trans
    ((bounded_memLp ν (measured hX p) (bounded hX p)).coeFn_toLp.symm)

theorem carry_eq : carry hν (V ν p X hX) = borel p X := by
  have hm := bounded_memLp ν (measured hX p) (bounded hX p)
  have he : ⇑(V ν p X hX).val =ᵐ[ν.toMeasure] ν.toMeasure[read p X | face] := by
    rw [observe_eq]
    exact MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le hm
  apply Lp.ext
  refine (Axis.Purity.Plate.carry_condExp hν (hm.integrable one_le_two) he).trans
    ((Filter.EventuallyEq.of_eq ?_).trans (borel_zero hX p).symm)
  change _ = vacuum[X ∘ reindex (Positive.Transfer.move p).symm | observed 2 (Positive.Transfer.plane 0)]
  congr 1
  funext σ
  change X (reindex (turn p) (reindex (turn 0).symm σ)) = X _
  refine congrArg X (funext fun z => congrArg σ ?_)
  change (turn 0).symm (turn p z) = (Positive.Transfer.move p).symm z
  funext j
  fin_cases j <;> simp [Selection.Network.Eliminate.Origin.Outside.turn_apply,
    Selection.Network.Eliminate.Origin.Outside.turn_symm_apply,Positive.Transfer.move]
  omega

theorem real_row : (whole ν).act (V ν p X hX) = V ν p X hX := by
  refine Subtype.ext (Lp.ext ?_)
  refine (Axis.Dilation.Reality.square_ae ν.toMeasure (V ν p X hX).val).trans ?_
  filter_upwards [V_ae ν p X hX] with σ hσ
  rw [hσ,Function.comp_apply,Complex.conj_ofReal]

theorem real_pair (w : Whole ν) :
    ⟪carry hν w,borel p X⟫_ℝ = (⟪w,V ν p X hX⟫_ℂ).re := by
  let y := V ν p X hX
  rw [← carry_eq hν hX p]
  change ⟪carry hν w,carry hν y⟫_ℝ = (⟪w.val,y.val⟫_ℂ).re
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) w.val y.val))
  simp only [Complex.reCLM_apply]
  have hm : MeasurableEmbedding (reindex (N := 2) (turn 0).symm) :=
    (reindex (turn 0).symm).continuous.measurableEmbedding
      (Function.LeftInverse.injective (Stiffness.Markov.reindex_symm _))
  rw [← (back_preserving hν).integral_comp hm (fun σ => (⟪w.val σ,y.val σ⟫_ℂ).re)]
  refine integral_congr_ae ?_
  filter_upwards [carry_ae hν w,carry_ae hν y,
    (back_preserving hν).quasiMeasurePreserving.ae (V_ae ν p X hX)] with σ hw hy hσ
  change y.val (reindex (turn 0).symm σ) = _ at hσ
  rw [hw,hy,hσ,Function.comp_apply,Real.inner_apply,RCLike.inner_apply']
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen
end
