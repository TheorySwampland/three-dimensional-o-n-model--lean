module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Average

/-! Exact dimensions of the entire low space transfer before imposing symmetry. A projection is used only where its finite-dimensional range has been established. -/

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

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical
open Forecast (layer)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Symmetry (sector sector_finite)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


def whole (K : Kernel 2) (Δ p : ℝ) : Hall K Δ →L[ℝ] Hall K Δ :=
  if _h : FiniteDimensional ℝ (layer K Δ p) then
    (layer K Δ p).starProjection else 0

theorem whole_eq (h : FiniteDimensional ℝ (layer K Δ p)) :
    whole K Δ p = (layer K Δ p).starProjection := dite_eq_left h

def part (Q : FieldLaw 2) (K : Kernel 2) (Δ p : ℝ) : Hall K Δ →L[ℝ] Hall K Δ :=
  if h : Data Q K Δ ∧ Interaction.OrthogonalLaw Q ∧ FiniteDimensional ℝ (layer K Δ p) then
    let _ := h.2.2
    let _ := sector_finite h.1 h.2.1 p
    (sector h.1 h.2.1 p).starProjection
  else 0

theorem part_eq (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)
    [FiniteDimensional ℝ (layer K Δ p)] [FiniteDimensional ℝ (sector s ho p)] :
    part Q K Δ p = (sector s ho p).starProjection := dite_eq_left ⟨s,ho,inferInstance⟩

theorem full [l.NeBot] (s : Spectrum Q Δ) (ha : Arbitrary l k δ Q Δ)
    (u : Motion l P k δ (normalizedLaw Q) (normalizedKernel Q) Δ)
    (hd : d < p) (hp : 0 ≤ p) (hq : p < D) (hD : 2 ≤ D)
    (he : low Q Δ D = low Q Δ d) (hp' : low Q Δ p = low Q Δ d) :
    ∀ᶠ i in l, FiniteDimensional ℝ (layer (k i) (δ i) p) ∧
      size (layer (k i) (δ i) p) = size (low Q Δ p) := by
  obtain ⟨C,_,hc⟩ := Low.chart (P := P) s ha hd hp le_rfl hq hD he
  filter_upwards [u.near,hc] with i hi ht
  obtain ⟨e⟩ := (ht hi).2
  have hf := FiniteDimensional.of_injective e.read.toLinearMap e.read.injective
  refine ⟨hf,?_⟩
  rw [hp']
  simpa only [size,Low.dim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    using e.read.finrank_eq

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
