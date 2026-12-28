module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Mass
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projected

/-! Insert an arbitrary invariant local reading before averaging the
pair. The quarter average is transferred onto the terminal vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair Observable vacuum)
open Wall.Separation (fieldMeasure)
open Mixing (average averaged turn reflection average_depends)
open Axial (far shifted)
open Delete

theorem expectation (U : Pair) (F : Observable) :
    (∫ σ, F σ ∂(fieldMeasure U).toMeasure) = ∫ σ, (F * U.X) σ * U.Y σ ∂vacuum := by
  change (∫ σ, F σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (U.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul U.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [ENNReal.toReal_ofReal (U.source_nonneg σ),smul_eq_mul]
  rw [Pair.source,ContinuousMap.mul_apply]
  ring

theorem invariant (U : Pair) {F : Observable} (hF : ∀ σ, F (turn σ) = F σ) :
    (∫ σ, F σ ∂(fieldMeasure (averaged U)).toMeasure) =
      ∫ σ, average (F * U.X) σ * U.Y σ ∂vacuum := by
  have he : F * average U.X = average (F * U.X) := by
    ext σ
    simp only [Mixing.average,ContinuousMap.coe_mk,ContinuousMap.mul_apply,hF]
    ring
  rw [expectation]
  change (∫ σ, (F * average U.X) σ * average U.Y σ ∂vacuum) = _
  rw [he,one_side]

variable {ι : Type*} {N : ι → ℕ} {K : Family N Axial.width}
  {d : ℝ} {m j : ℕ} {i : ι} {U : Pair}

theorem side {X V : Observable} (hh : 1 ≤ size (Axial.width j) (N i)) (hp : 1 ≤ 2^m*N i)
    (hv : DependsOn V (Stiffness.Markov.lower 2 ((2^m*N i:ℕ):ℤ)))
    (hx : ∀ σ, X σ = Axial.width j ^ (-d) * V σ)
    (hy : ∀ σ, U.Y σ = far m ^ (2*d) * shifted N K d (far m) j i σ) :
    (∫ σ, X σ * U.Y σ ∂vacuum) =
      weight d m j ^ 2 * reflection V (sample K j i) (2^m * N i) := by
  change _ = _ * reflection V (read _ (K j i)) _
  rw [← reflected hh hp hv,weight,← Axial.cost_eq,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hx,hy,Axial.shifted_eq]
  exact Axial.multiply ..

def localVector (K : Family N Axial.width) (d : ℝ) (m j : ℕ) (i : ι) (F : Observable) :=
  weight d m j • wave (2^m * N i) (F * sample K j i)

set_option maxHeartbeats 600000 in
theorem insert {F : Observable} (hh : 1 ≤ size (Axial.width j) (N i)) (hp : 1 ≤ 2^m*N i)
    (hv : DependsOn F (Stiffness.Markov.lower 2 ((2^m*N i:ℕ):ℤ)))
    (hF : ∀ σ, F (turn σ) = F σ)
    (hx : ∀ σ, U.X σ = Axial.width j ^ (-d) * sample K j i σ)
    (hy : ∀ σ, U.Y σ = far m ^ (2*d) * shifted N K d (far m) j i σ) :
    (∫ σ, F σ ∂(fieldMeasure U).toMeasure) =
      ⟪localVector K d m j i F,signal d K m (j,i)⟫_ℝ ∧
    (∫ σ, F σ ∂(fieldMeasure (averaged U)).toMeasure) =
      ⟪localVector K d m j i F,projected d K m (j,i)⟫_ℝ := by
  have hs : DependsOn (F * sample K j i) (Stiffness.Markov.lower 2 ((2^m*N i:ℕ):ℤ)) :=
    fun _ _ he => congrArg₂ (· * ·) (hv he) (below hp (K j i) he)
  have he (σ) : (F * U.X) σ = Axial.width j ^ (-d) * (F * sample K j i) σ := by
    rw [ContinuousMap.mul_apply,hx,ContinuousMap.mul_apply,mul_left_comm]
  have hk : DependsOn (sample K j i) (Stiffness.Markov.lower 2 ((2^m*N i:ℕ):ℤ)) :=
    below hp (K j i)
  constructor
  · rw [expectation,side hh hp hs he hy,mirror hs hk]
    simp only [localVector,signal,real_inner_smul_left,real_inner_smul_right,sq,mul_assoc]
  · rw [invariant U hF,side hh hp (average_depends hs) (Exterior.average_scale he) hy,
      dual,mirror hs (average_depends hk)]
    simp only [localVector,projected,real_inner_smul_left,real_inner_smul_right,sq,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
