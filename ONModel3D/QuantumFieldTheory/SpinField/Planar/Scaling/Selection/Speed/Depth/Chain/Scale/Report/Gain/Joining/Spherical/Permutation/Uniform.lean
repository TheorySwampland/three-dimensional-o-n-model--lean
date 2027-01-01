module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Average

/-! Transfer the same coordinate chart to all nearby signed laws in the finite group sector. -/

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
open Spherical.Rank (Chart size whole full whole_eq Limit constant)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


theorem uniform [l.NeBot] (s : Spectrum Q Δ) (ha : Arbitrary l k δ Q Δ)
    (u : Motion l P k δ (normalizedLaw Q) (normalizedKernel Q) Δ)
    (ho : ∀ᶠ i in l, SignedLaw (P i))
    (hd : d < p) (hp : 0 ≤ p) (hq : p < D) (hD : 2 ≤ D)
    (he : low Q Δ D = low Q Δ d) (hp' : low Q Δ p = low Q Δ d) :
    let U := sector u.base (SignedLaw.of_orthogonal s.orthogonal) p
    ∃ (x : Fin (size U) → Combination) (C : ℝ), 1 ≤ C ∧ Nonempty (Chart U x C) ∧
      (∀ᶠ i in l, FiniteDimensional ℝ (layer (k i) (δ i) p) ∧
        ∀ (v : Data (P i) (k i) (δ i)) (h : SignedLaw (P i)),
        size (sector v h p) = size U ∧ Nonempty (Chart (sector v h p) x C)) ∧
      (∀ x : Combination, let _ := s.system.finite p
        let _ := sector_finite u.base (SignedLaw.of_orthogonal s.orthogonal) p
        Strong l (fun i => part (P i) (k i) (δ i) p (labels (k i) (δ i) x))
          (U.starProjection (labels (normalizedKernel Q) Δ x))) := by
  intro U
  have hf := full s ha u hd hp hq hD he hp'
  let A := fun i => part (P i) (k i) (δ i) p
  let B := fun i => whole (k i) (δ i) p
  have hb : CutsAt l p B :=
    hf.mono fun _ h => ⟨h.1,whole_eq h.1⟩
  have hw : SectorAt l P p A := by
    filter_upwards [u.near,ho,hf] with i hi hi' hw
    let _ := hw.1
    let hu := sector_finite hi hi' p
    exact ⟨hi,hi',hu,part_eq hi hi'⟩
  let _ := s.system.finite p
  let _ := sector_finite u.base (SignedLaw.of_orthogonal s.orthogonal) p
  have hl : Limit l (low Q Δ p) B :=
    fun x => (u.label x).project u hd hq hp' (he.trans hp'.symm) hp hb
  have hv : Limit l U A := averaged u.base (SignedLaw.of_orthogonal s.orthogonal) u hp hw hb hl
  obtain ⟨x,C,hC,hu,ht⟩ := constant u hv hl (sector_low u.base (SignedLaw.of_orthogonal s.orthogonal) p)
  refine ⟨x,C,hC,hu,?_,hv⟩
  filter_upwards [hf,ht] with i hi hj
  refine ⟨hi.1,fun v h => ?_⟩
  let _ := hi.1
  let _ := sector_finite v h p
  exact hj _ _ (sector_low v h p) (part_eq v h) (whole_eq hi.1) hi.2

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
