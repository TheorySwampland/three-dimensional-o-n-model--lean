module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Dilation

/-!
# Identification of the primary in the Ward unit

Once the magnetic shear is nonzero, a dilation test on two spins
determines all nine radial vectors. In particular there is exactly
one neutral primary with the full magnetic Ward action.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror

open Critical Scaling NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory QFTInfra.Field.CorrelationFunction
open WardFlux.Single
open Stress.Visible.Spin
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {c : Fixed.Part}
    {T : Family (Primary (magneticExtension K) Δ 3)}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)

include hν hS h

theorem reference_pair (hB : B ≠ 0)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : values T = tensor K Δ B) :
    pairDilation (active (magneticExtension K) Δ (values T)) = Δ := by
  have hq (i j : Fin 3) : T i j = (1:ℝ) • T i j := (one_smul _ _).symm
  rw [active_pair_of_reference hν hS h hv hq, one_mul, pairDilation_of_shear hν hS h hl,
    div_self hB, one_mul]

include ht hc hb

theorem active_values_of_pair (hB : B ≠ 0)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hT : Covariant (angles hc hb 3) T) (hn : Neutral (component c T)) :
    values T = (pairDilation (active (magneticExtension K) Δ (values T)) / Δ) •
      tensor K Δ B := by
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc hb (weak_tensor hν hS h (Shear.bareUnit Δ))
  obtain ⟨R,hR,hr⟩ := reference hν hS h hc hb (weak_tensor hν hS h B)
  obtain ⟨q,hq,_⟩ := Fixed.Gap.Visitor.unique_primary_coefficient hν hS h ht hB hl
    hc hb hW hw hT hn
  obtain ⟨r,hs,_⟩ := Fixed.Gap.Visitor.unique_primary_coefficient hν hS h ht hB hl
    hc hb hW hw hR (reference_neutral hν hS h hr c)
  have hd := (one_half_pos.trans h.lower).ne'
  have he : r * pairDilation (Shear.Single.ordered K Δ (Shear.bareUnit Δ)) = Δ :=
    (active_pair_of_reference hν hS h hw hs).symm.trans (reference_pair hν hS h hB hl hr)
  have hnz : pairDilation (Shear.Single.ordered K Δ (Shear.bareUnit Δ)) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hd he.symm
  have hu : pairDilation (active (magneticExtension K) Δ (values T)) / Δ * r = q := by
    apply mul_right_cancel₀ hnz
    rw [mul_assoc,he,div_mul_cancel₀ _ hd,active_pair_of_reference hν hS h hw hq]
  rw [← hr]
  funext i j
  rw [Pi.smul_apply,Pi.smul_apply]
  change (T i j).val = _ • (R i j).val
  rw [hq,hs,Submodule.coe_smul,Submodule.coe_smul,smul_smul,hu]

theorem active_law_iff_reference
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hT : Covariant (angles hc hb 3) T) (hn : Neutral (component c T)) :
    LocalLaw (active (magneticExtension K) Δ (values T)) K Δ ↔
      B ≠ 0 ∧ values T = tensor K Δ B := by
  rw [active_local_iff_pair hν hS h ht hc hb hT hn]
  refine ⟨fun hp => ?_,fun he => reference_pair hν hS h he.1 hl he.2⟩
  have hd := (one_half_pos.trans h.lower).ne'
  have hnz := shear_ne_of_active_pair hν hS h ht hc hb hT hn (hp.trans_ne hd)
  rw [tendsto_nhds_unique (Shear.square_tendsto hν hS h) hl] at hnz
  refine ⟨hnz,?_⟩
  have he := active_values_of_pair hν hS h ht hc hb hnz hl hT hn
  rwa [hp,div_self hd,one_smul] at he

theorem unique_ward_primary (c : Fixed.Part) (hB : B ≠ 0)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    ∃! T : Family (Primary (magneticExtension K) Δ 3),
      Covariant (angles hc hb 3) T ∧ Neutral (component c T) ∧
      LocalLaw (active (magneticExtension K) Δ (values T)) K Δ := by
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc hb (weak_tensor hν hS h B)
  have hw' : Neutral (component c W) := reference_neutral hν hS h hw c
  refine ⟨W,⟨hW,hw',(active_law_iff_reference hν hS h ht hc hb hl hW hw').mpr ⟨hB,hw⟩⟩,?_⟩
  rintro T ⟨hT,hn,hL⟩
  have he := ((active_law_iff_reference hν hS h ht hc hb hl hT hn).mp hL).2.trans hw.symm
  exact funext fun i => funext fun j => Subtype.ext (congrFun (congrFun he i) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
