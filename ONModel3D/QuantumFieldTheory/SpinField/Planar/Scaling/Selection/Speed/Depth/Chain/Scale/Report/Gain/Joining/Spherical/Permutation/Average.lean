module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Label

/-! Project averaged labels along a family carrying only signed color symmetry. -/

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

namespace Permutation

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical
open Forecast (layer)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Symmetry (meanLabel)
open Spherical.Rank (Limit)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


def part (Q : FieldLaw 2) (K : Kernel 2) (Δ p : ℝ) : Hall K Δ →L[ℝ] Hall K Δ :=
  if h : Data Q K Δ ∧ SignedLaw Q ∧ FiniteDimensional ℝ (layer K Δ p) then
    let _ := h.2.2
    let _ := sector_finite h.1 h.2.1 p
    (sector h.1 h.2.1 p).starProjection
  else 0

theorem part_eq (s : Data Q K Δ) (ho : SignedLaw Q)
    [FiniteDimensional ℝ (layer K Δ p)] [FiniteDimensional ℝ (sector s ho p)] :
    part Q K Δ p = (sector s ho p).starProjection := dite_eq_left ⟨s,ho,inferInstance⟩

variable {A B : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    [FiniteDimensional ℝ (layer K Δ p)] (s : Data Q K Δ) (ho : SignedLaw Q)
    [FiniteDimensional ℝ (sector s ho p)]

def SectorAt (l : Filter I) (P : I → FieldLaw 2) (p : ℝ)
    (A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)) : Prop :=
  ∀ᶠ i in l, ∃ (v : Data (P i) (k i) (δ i)) (hv : SignedLaw (P i))
    (_ : FiniteDimensional ℝ (sector v hv p)), A i = (sector v hv p).starProjection

theorem averaged (u : Motion l P k δ Q K Δ) (hp : 0 ≤ p)
    (ha : SectorAt l P p A) (hb : CutsAt l p B)
    (hl : Limit l (layer K Δ p) B) : Limit l (sector s ho p) A := by
  intro x
  rw [projection s ho hp,average_label]
  have ht := (hl (meanLabel x)).sub (u.vac.smul ((u.label x).test u.vac.weak))
  apply ht.congr
  filter_upwards [ha,hb] with i hi hj
  obtain ⟨v,hv,_,he⟩ := hi
  obtain ⟨_,hf⟩ := hj
  rw [he,hf,projection v hv hp,average_label]

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
