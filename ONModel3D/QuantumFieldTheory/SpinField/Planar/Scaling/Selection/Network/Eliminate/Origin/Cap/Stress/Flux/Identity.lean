module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Shrink
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Identification of the normalised frame estimates with physical
charges, first for an arbitrary path and then for the two motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {R d B : ℝ} {x : Point 2} {z : Config 2 n} {v : ℝ → Point 2}
    {c : Panel → Fin 3 → Fin 3 → ℝ}

/-- The effect in the unit frame equals the action along the physical
path, with one factor of length from the cutoff gradient. -/
theorem effect_eq (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (hv : Guided v c B) (η : Fin n → Mark) (μ : Mark)
    (V : ℝ → Point 2 → Point 2)
    (he : ∀ q : Panel, ∀ i j, c q i j = fderiv ℝ collar q.2 (axis i) * V q.1 (frameMap x d q.2) j) :
    effect Λ Δ W η z x d v c μ = d * ∫ r in Set.Icc (0:ℝ) 1,
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (frameMap x d (v r)) z)) (V r) (shrink x d) := by
  have hc := hv.weigh_continuous (S.stage_mean h hd hd' hv η μ)
  rw [effect,panel_integral hc,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [charge_frame x hd]
  refine congrArg (d^3 * ·) (integral_congr_ae (.of_forall fun y => ?_))
  simp only [panelWork,he,tagPair,stage,tensorAt_apply]

theorem charge_smul (H : Point 2 → Tensor) (V : Point 2 → Point 2) (χ : Point 2 → ℝ) (u : ℝ) :
    charge H (fun y => u • V y) χ = u * charge H V χ := by
  rw [charge,charge,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem effect_shift (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (η : Fin n → Mark) (μ : Mark) (j : Fin 3) {u : ℝ} (hu : |u| ≤ reach) :
    effect Λ Δ W η z x d (straight j u) (pull j u) μ = (d*u) * ∫ r in Set.Icc (0:ℝ) 1,
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (x + (r*(d*u)) • axis j) z))
        (fun _ => axis j) (shrink x d) := by
  obtain ⟨_,_,hg⟩ := straight_guided
  have he (q : Panel) (i k : Fin 3) : pull j u q i k = fderiv ℝ collar q.2 (axis i) *
      (u • (axis j : Point 2)) k := by
    simp [pull,axis,Pi.single_apply,mul_ite,mul_comm]
  rw [effect_eq S h hd hd' (hg j u hu) η μ (fun _ _ => u • axis j) he,mul_assoc d u,← integral_const_mul u]
  refine congrArg (d * ·) (integral_congr_ae (.of_forall fun r => ?_))
  dsimp only [straight]
  rw [frameMap_step,mul_left_comm d r u]
  exact charge_smul _ (fun _ => axis j) _ _

theorem effect_anchor (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (h₁ : d ≤ 1) (η : Fin n → Mark) (μ : Mark)
    {V : Point 2 → Point 2} (hV : ContDiff ℝ ∞ V) :
    effect Λ Δ W η z x d (fun _ => base) (anchor (frameField V x d)) μ =
      d * charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun y => V y - V x) (shrink x d) := by
  obtain ⟨_,_,hg⟩ := anchor_guided hV x
  rw [effect_eq S h hd hd' (hg d ⟨hd.le,h₁⟩) η μ (fun _ y => V y - V x) (fun _ _ _ => rfl)]
  simp only [frameMap_base,setIntegral_const,Real.volume_real_Icc,sub_zero,zero_le_one,max_eq_left,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
