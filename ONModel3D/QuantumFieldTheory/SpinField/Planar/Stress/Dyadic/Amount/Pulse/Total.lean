module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far

/-!
# The projection estimate in the physical free volume

The near-pair bound fixes the deletion radius uniformly at each
precision cap. For the remaining pairs the same radius is used in
the estimates of the prediction of a spin and of a spin difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Height.Distance Block
open scoped ENNReal Classical


variable {ν : Grid.Law} {η c d : ℝ}

private theorem family_of_envelope (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (he : ∀ M : ℝ, 0 < M → Cost.Envelope ν M)
    (hs : ResidualSplit ν) : ResidualFamily ν := by
  obtain ⟨K,hK,hf⟩ := Far.estimate hν ht
  apply hs.of_loss hν
  intro M δ hM hδ
  obtain ⟨u,hu,hu',hr⟩ := Cost.row_bill hν (he M hM) hM hδ
  refine ⟨u,Error.price K u,hu,hu',Error.price_pos hK hu,?_⟩
  filter_upwards [hr] with L hL
  intro I _ N r ω b j A B D y v J x hp hJ ha hb hab hscale hq
  have h₁ := hL.2 hp hJ ha hb hab (fun e => (hscale e).1) x hq
  have h₂ := Error.loss hν hf hK hM hu hu' hL.1 hp ha hb hab hscale hq J
  exact h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) le_rfl)

theorem residualFamily_regular (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R, NonGaussian.Charge.Regular (boxSum ν) (3/2 + η) c R)
    (hs : ResidualSplit ν) : Block.ResidualFamily ν :=
  family_of_envelope hν ht (fun _ hM => Cost.envelope_regular hν ht hη hc hg hM) hs

theorem residualFamily (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hc : 0 < c) (hg : Scaling.Thermal.Reheat.Growth η c d)
    (hs : ResidualSplit ν) : Block.ResidualFamily ν :=
  family_of_envelope hν ht (fun _ hM => Cost.envelope_growth hν ht hη hc hg hM) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
