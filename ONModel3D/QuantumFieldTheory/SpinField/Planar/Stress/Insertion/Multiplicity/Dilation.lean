module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Unique

/-!
# Detecting a neutral spin-two primary by one magnetic charge

If the shear vanishes, the bare shear state is zero. Every neutral
primary is then orthogonal to the reference, so all its local magnetic
charges vanish. With nonzero shear, multiplicity one determines all
charges by the same two-point dilation measurement.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror

open Critical Scaling NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory QFTInfra.Field.CorrelationFunction
open WardFlux WardFlux.Single
open Stress.Visible.Spin
open scoped Topology ContDiff InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ} {y : Config 2 n} {V : Point 2 → Point 2} {c : Fixed.Part}
    {g : Point 2 → ℝ} {d : Fin n → ℝ}
    {T : Family (Primary (magneticExtension K) Δ 3)}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : Neutral (component c T))

include hν hS h ht hc hb hT hn

theorem active_law_of_zero_shear
    (hz : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) = 0) :
    LocalLaw (active (magneticExtension K) Δ (values T)) (fun _ _ _ => 0) Δ := by
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc hb (weak_tensor hν hS h (Shear.bareUnit Δ))
  have he := (tendsto_nhds_unique (reference_square hν hS h hw)
    (Shear.square_tendsto hν hS h)).trans hz
  have hzero : W 0 1 = 0 := Subtype.ext (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))))
  have ho := orthogonal_of_shear hT hW (by rw [hzero, inner_zero_right])
  have hn' := neutral_entries hc hb hT hn
  have hp := active_primary hc hb hT hn'
  have h₃ := three_zero hν hS h hc hb hW hw hT ho hn'
    (Shear.bareUnit_ne (one_half_pos.trans h.lower)) hp
  have hl := leading_of_three_zero hν hS h ht (Fusion.Odd.simple_of_conformal hν hS h)
    hc hb hn' hp h₃
  intro _ l _ _ _ _ hy
  exact active_localLaw hν hS h hT hn' hp hl l hy

theorem shear_ne_of_active_pair
    (hp : pairDilation (active (magneticExtension K) Δ (values T)) ≠ 0) :
    sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0 := by
  intro hz
  have hl : LocalLaw (active (magneticExtension K) Δ (values T)) (fun _ _ _ => 0) Δ :=
    active_law_of_zero_shear hν hS h ht hc hb hT hn hz
  apply hp
  rw [pairDilation, hl.isolated _ Pole.injective contDiff_id Killing.dilation pair_captures]
  simp [localAction]

theorem active_charge_of_pair (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hg : ContDiff ℝ ∞ g)
    (hg' : HasCompactSupport g) (he : ∀ i, g =ᶠ[𝓝 (y i)] (fun _ => d i)) :
    localCharge (active (magneticExtension K) Δ (values T)) l y V g =
      pairDilation (active (magneticExtension K) Δ (values T)) / Δ *
        ∑ i, d i * localAction Δ (K n l) y V i := by
  by_cases hz : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) = 0
  · have hl : LocalLaw (active (magneticExtension K) Δ (values T)) (fun _ _ _ => 0) Δ :=
      active_law_of_zero_shear hν hS h ht hc hb hT hn hz
    rw [hl l hy hV hk hg hg' he, pairDilation,
      hl.isolated _ Pole.injective contDiff_id Killing.dilation pair_captures]
    simp [localAction]
  have hs := Shear.square_tendsto hν hS h
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc hb (weak_tensor hν hS h (Shear.bareUnit Δ))
  obtain ⟨q,hq,_⟩ := Fixed.Gap.Visitor.unique_primary_coefficient hν hS h ht hz hs
    hc hb hW hw hT hn
  rw [active_charge_of_reference hν hS h hw hq l hy he,
    active_pair_of_reference hν hS h hw hq, pairDilation_of_shear hν hS h hs,
    localCharge_of_shear hν hS h hs _ l hy hV hk hg hg' he]
  have hd := (one_half_pos.trans h.lower).ne'
  rw [← mul_assoc q _ Δ, mul_div_cancel_right₀ _ hd, mul_assoc]

theorem active_local_iff_pair :
    LocalLaw (active (magneticExtension K) Δ (values T)) K Δ ↔
      pairDilation (active (magneticExtension K) Δ (values T)) = Δ := by
  refine ⟨fun hl => hl.pair h.normalization, ?_⟩
  intro hp m l w F f e hw hF hk hf hfg he
  rw [active_charge_of_pair hν hS h ht hc hb hT hn l hw hF hk hf hfg he,
    hp, div_self (one_half_pos.trans h.lower).ne', one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
