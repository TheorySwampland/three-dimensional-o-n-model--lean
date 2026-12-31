module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Label

/-! Apply the finite group average to the labels before cutting. The centered sector projection then differs by one explicit vacuum coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow
open Network.Flow.Cut (Combination Label norm_of_pair)
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm flow_contract)
open scoped Topology
open Symmetry (meanLabel sector average_label sector_finite)
open Forecast (layer)
open Network.Flow.Cut (blank)
open scoped Classical

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2}
    {v w : ∀ i, Hall (k i) (δ i)} {v₀ w₀ : Hall K Δ}
    {B p q d D : ℝ}


theorem Strong.congr (h : Strong l v v₀) (he : ∀ᶠ i in l, v i = w i) : Strong l w v₀ := by
  obtain ⟨C,hC⟩ := h.weak.1
  refine ⟨⟨⟨C,?_⟩,fun a => (h.weak.2 a).congr' ?_⟩,fun {y y₀} hy => (h.test hy).congr' ?_⟩
  · filter_upwards [hC,he] with i hi hi'
    rwa [← hi']
  · filter_upwards [he] with i hi
    rw [hi]
  filter_upwards [he] with i hi
  rw [hi]

theorem Motion.vac (u : Motion l P k δ Q K Δ) :
    Strong l (fun i => vacuum (k i) (δ i)) (vacuum K Δ) := by
  have ht := u.label (Finsupp.single blank 1)
  simp only [labels,Cut.evaluate_single,one_smul] at ht
  exact ht

namespace Rank

variable {A B : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    [FiniteDimensional ℝ (layer K Δ p)] (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)
    [FiniteDimensional ℝ (sector s ho p)]

def SectorAt (l : Filter I) (P : I → FieldLaw 2) (p : ℝ)
    (A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)) : Prop :=
  ∀ᶠ i in l, ∃ (v : Data (P i) (k i) (δ i)) (hv : Interaction.OrthogonalLaw (P i))
    (_ : FiniteDimensional ℝ (sector v hv p)), A i = (sector v hv p).starProjection

theorem averaged (u : Motion l P k δ Q K Δ) (hp : 0 ≤ p)
    (ha : SectorAt l P p A) (hb : CutsAt l p B)
    (hl : Limit l (layer K Δ p) B) : Limit l (sector s ho p) A := by
  intro x
  rw [Symmetry.projection s ho hp,average_label]
  have ht := (hl (meanLabel x)).sub (u.vac.smul ((u.label x).test u.vac.weak))
  apply ht.congr
  filter_upwards [ha,hb] with i hi hj
  obtain ⟨v,hv,_,he⟩ := hi
  obtain ⟨_,hf⟩ := hj
  rw [he,hf,Symmetry.projection v hv hp,average_label]

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
