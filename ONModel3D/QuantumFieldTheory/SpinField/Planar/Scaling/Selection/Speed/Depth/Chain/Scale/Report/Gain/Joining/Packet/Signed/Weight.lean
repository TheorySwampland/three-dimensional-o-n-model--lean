module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Average positive cylinder approximants under the signed action on the moving field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Reference MeasureTheory Filter Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged.Omit
open scoped Topology Classical
open UniqueCFT.Report (Law)
open Stress

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ} {W : Reader A}
  {φ : Group3 →* Equiv.Perm A}

theorem signed_weights (hc : ConformalLaw μ Δ) (ho : SignedLaw μ)
    (hw : Inside W a)
    (he : ∀ᵐ ω ∂μ.toMeasure, ∀ g b, (W.law (transform g ω)).mass ((φ g).symm b) =
      (W.law ω).mass b) :
    ∃ Y : ℕ → A → Field 2 → ℝ, (∀ n b, Cylinder a (Y n b)) ∧
      (∀ (n : ℕ) b ω, 1/((n:ℝ)+1) ≤ Y n b ω) ∧
      (∀ n g ω b, Y n ((φ g).symm b) (transform g ω) = Y n b ω) ∧
      ∀ᵐ ω ∂μ.toMeasure, ∀ b, Tendsto (fun n => Y n b ω) atTop
        (𝓝 (Fintype.card Group3 * (W.law ω).mass b)) := by
  choose F hF hp ht using fun b => hw.cylinder μ b
  let Z := fun n b (g : Group3) => F ((φ g).symm b) n ∘ transform g
  let Y := fun (n : ℕ) b ω => 1/((n:ℝ)+1) + ∑ g, Z n b g ω
  refine ⟨Y,fun n b => ?_,fun n b ω => ?_,fun n g ω b => ?_,?_⟩
  · exact Cylinder.compose (F := Z n b) (fun g => (hF _ _).rotate g)
      (g := fun z => 1/((n:ℝ)+1) + ∑ g, z g)
      (continuous_const.add (continuous_finsetSum _ fun g _ => continuous_apply g))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hp _ _ _)
  · refine congrArg (1/((n:ℝ)+1) + ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_)
    intro h
    simp only [Z,Function.comp_apply,transform_product,Equiv.coe_mulLeft,map_mul]
    rfl
  · have ht' : ∀ᵐ ω ∂μ.toMeasure, ∀ g b, Tendsto (fun n => Z n b g ω) atTop
        (𝓝 ((W.law (transform g ω)).mass ((φ g).symm b))) :=
      ae_all_iff.mpr fun g => ae_all_iff.mpr fun b =>
        (ho.transform_ae hc g).quasiMeasurePreserving.ae (ht _)
    filter_upwards [ht',he] with ω hv hu b
    have hs := tendsto_one_div_add_atTop_nhds_zero_nat.add
      (tendsto_finsetSum Finset.univ fun g _ => hv g b)
    simpa only [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_add] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
