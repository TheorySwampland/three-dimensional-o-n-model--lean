module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Weight

/-! Expand the full finite bond law at the temperature determined by a
constant radial cap. The spin sign changes preserve the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Expansion

open Critical.AxialComparison
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Tail
open Stress.Fixed.Gap.Arm.Band
open Stress.Fixed.Gap.Arm.Band.Path
open Sign.Sample
open Exclusion.Delete.Single (likelihood continuous_likelihood)
open Classical

variable {Ω : Finset Site} {β : ℝ}

/-- Each bond has two radial factors. -/
def joint (d : ℝ) (u : Pattern 2 Ω) (ω : BondState Ω) : ℝ :=
  (∏ e : Bond Ω, edge (d^2 * strength u e) (flat ω e)) *
    (graph (full Ω)).multiplicity (flat ω)

theorem continuous_joint (d : ℝ) (ω : BondState Ω) :
    Continuous (fun u : Pattern 2 Ω => joint d u ω) := by
  refine Continuous.mul (continuous_finsetProd _ fun e _ => ?_) continuous_const
  refine (continuous_edge (flat ω e)).comp (continuous_const.mul ?_)
  exact (continuous_const.mul (((EuclideanSpace.proj e.1).continuous.comp
    (continuous_apply (Angle.start Ω e.2)).subtypeVal).abs)).mul
      (((EuclideanSpace.proj e.1).continuous.comp
        (continuous_apply (Angle.stop Ω e.2)).subtypeVal).abs)

private theorem free (hβ : 0 ≤ β) (u : Pattern 2 Ω) :
    ONModel3D.weight β Ω 0 u =
      ∏ e : Bond Ω, Real.exp (β *
        (component u ((graph (full Ω)).left e) * component u ((graph (full Ω)).right e))) := by
  rw [← Stiffness.PlaneSum.freeGraph_weight hβ Ω]
  change XY.angleWeight (NonGaussian.Bridge.freeGraph hβ Ω).charge (fun _ => β) 1 _ = _
  rw [← Angle.freeGraph_eq Ω hβ, Sign.planar_graph, Critical.Amplitude.coords_points]
  rw [← Real.exp_sum, Fintype.sum_prod_type_right]
  unfold planarWeight
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [Fin.sum_univ_two, mul_add]
  rfl

private def read (β : ℝ) (ω : BondState Ω) (u : Pattern 2 Ω) : ℝ :=
  likelihood (fun _ => β) ω (fillRegion Ω (exterior 0) u) * ONModel3D.weight β Ω 0 u

private theorem product (hβ : 0 ≤ β) (ω : BondState Ω) (u : Pattern 2 Ω) :
    read β ω u =
      ∏ e : Bond Ω, FK.edge β (component u ((graph (full Ω)).left e))
        (component u ((graph (full Ω)).right e)) (flat ω e) := by
  rw [read, mul_comm, free hβ, likelihood]
  simp only [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  have hx : fillRegion Ω (exterior 0) u e.val.1 = u (Angle.start Ω e) := by
    rw [fillRegion, dite_eq_left (XY.Current.mem_internal.mp e.property).1]
    rfl
  have hy : fillRegion Ω (exterior 0) u (target e.val) = u (Angle.stop Ω e) := by
    rw [fillRegion, dite_eq_left (XY.Current.mem_internal.mp e.property).2]
    rfl
  simp only [Exclusion.Delete.Bond.opening, hx, hy]
  rfl

variable {d : ℝ}

private theorem point (hβ : 0 ≤ β) (he : betaChi * d * d = β)
    (ω : BondState Ω) (u : Pattern 2 Ω) (τ : Node Ω → Bool) :
    read β ω (rotate (pick u τ) u) =
      if (graph (full Ω)).Aligned (flat ω) τ then
        ∏ e, edge (d^2 * strength u e) (flat ω e) else 0 := by
  rw [product hβ, ← Sign.Partition.product_constrained]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h : β * (|component u ((graph (full Ω)).left e)| *
      |component u ((graph (full Ω)).right e)|) = d^2 * strength u e := by
    rw [← he]
    change betaChi * d * d * (|(u (Angle.start Ω e.2)).val e.1| *
      |(u (Angle.stop Ω e.2)).val e.1|) = _
    unfold strength
    ring
  rw [coordinate, coordinate, FK.edge_signed, radius_abs, radius_abs, h]
  rfl

private theorem sign_sum (hβ : 0 ≤ β) (he : betaChi * d * d = β)
    (ω : BondState Ω) (u : Pattern 2 Ω) :
    (∑ τ : Node Ω → Bool, read β ω (rotate τ u)) = joint d u ω := by
  rw [← Equiv.sum_comp (pick u) (fun τ => read β ω (rotate τ u)), joint,
    Network.multiplicity, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun τ _ => ?_
  · ext τ
    simp only [Finset.mem_univ]
  · rw [point hβ he]
    simp only [mul_ite, mul_one, mul_zero]

private theorem integral (hβ : 0 ≤ β) (he : betaChi * d * d = β) (ω : BondState Ω) :
    (∫ u, joint d u ω ∂reference 2 Ω) =
      Fintype.card (Node Ω → Bool) * ∫ u, read β ω u ∂reference 2 Ω := by
  have hc : Continuous (read β ω) :=
    ((continuous_likelihood _ ω).comp (continuous_fill Ω (exterior 0))).mul
      (continuous_weight β Ω 0)
  have hi (τ : Node Ω → Bool) : Integrable (fun u => read β ω (rotate τ u))
      (reference 2 Ω) := (hc.comp (rotate τ).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hu (τ : Node Ω → Bool) :
      (∫ u, read β ω (rotate τ u) ∂reference 2 Ω) =
        ∫ u, read β ω u ∂reference 2 Ω :=
    (signAction_preserving (fun x => τ (0,x)) (fun x => τ (1,x))).integral_comp
      (rotate τ).measurableEmbedding (read β ω)
  simp only [← sign_sum hβ he, integral_finsetSum _ (fun τ _ => hi τ),
    hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem law (hβ : 0 ≤ β) (he : betaChi * d * d = β) (Ω : Finset Site) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : BondState Ω,
      (∫ σ, likelihood (fun _ => β) ω σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) =
        C * ∫ u : Pattern 2 Ω, joint d u ω ∂reference 2 Ω := by
  let N := (Fintype.card (Node Ω → Bool) : ℝ)
  let Z := ∫ u, ONModel3D.weight β Ω 0 u ∂reference 2 Ω
  have hN : 0 < N := by unfold N; positivity
  have hZ : 0 < Z := ONModel3D.StatisticalMechanics.partition_pos _ _ _
  refine ⟨(N * Z)⁻¹, by positivity, fun ω => ?_⟩
  rw [integral hβ he]
  change (∫ σ, (⟨likelihood (fun _ => β) ω, continuous_likelihood _ ω⟩ :
    C(SpinConfiguration 2, ℝ)) σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) = _
  rw [integral_volumeLaw, finiteExpectation]
  change (∫ u, read β ω u ∂reference 2 Ω) / Z =
    (N * Z)⁻¹ * (N * ∫ u, read β ω u ∂reference 2 Ω)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Expansion
end
