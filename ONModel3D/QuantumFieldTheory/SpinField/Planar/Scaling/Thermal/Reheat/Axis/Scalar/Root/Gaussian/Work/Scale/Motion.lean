module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Rotated

/-! A power-saving motion comparison on successively refined thermal lattices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Selection.Network.Eliminate.Origin.Cap.Law (answer)
open Equator.Trace.Source.Local.Report.External (Region Supported pairing)
open Equator.Trace.Source.Local.Report.External.Shell (drift price_le)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward.Detector (point)
open External.Shell (Equipped comparison)

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design} {η c C K : ℝ}

/-- The motion estimate holds for every thermal realization on exact
reciprocal meshes, with the same normalization as the limiting field. -/
theorem Sequence.motion (r : Sequence S Q) (ht : Current.BoundedTwist)
    (hd : d.Screened) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (m j : ℕ) (hK : 0 < K) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      let n := r.n i
      let ν := XY.freeState (r.b i)
      let z := fun _ : Spacing => r.z i
      ∀ {H : ℕ} {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential}
        {R : Finset Site}, 0 < (H:ℝ)/n → (H:ℝ)/n ≤ h⁻¹ →
        Region B (point (mesh n) ∘ x) v n (h * depth d.A h) R → R ⊆ box H →
        (∀ t, ‖point (mesh n) (x t)‖ ≤ (H:ℝ)/n) → Supported B ((H:ℝ)/n) →
        (∀ p q k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (B p q) y‖ ≤ K) → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) v l -
            answer ν d.window (Grid.heights d.k d.height) d.k n d.A h z l x B R| ≤ h ^ j := by
  obtain ⟨hA,a,θ,P,ha,hθ,hu⟩ := hd
  have hrot := Design.rotated (k := d.k) ht S (family S) d.window (by exact_mod_cast d.hk)
  have hP := zero_lt_one.trans_le (hu m).1
  filter_upwards [r.equip d hrot hg hη hc hA m,r.supply hA hθ (hu m).2,
    Response.Root.coarse_scale d.hA,
    (Response.Annulus.cutoff (zero_lt_one.trans hA)).eventually (comparison hP ha),
    price_le d.window d.k m hA ha hK j,Response.Coarse.small]
    with h hq hsup hs hm hprice hsmall
  filter_upwards [hq,hsup,r.fine.eventually hs] with i hq hsup hs
  intro n ν z H x v B R hpos hle hreg hR hx ho hb l
  obtain ⟨N,hk,hD,hℓ,hcomp,he⟩ := hsup
  obtain ⟨D,L,hq⟩ := hq
  have hq' : Equipped (r.b i) ν d.window z N.k m n h (depth d.A h) ((H:ℝ)/n) D L := by
    rw [hk]
    exact hq _ hpos hle
  have hf := hm rfl hs rfl hℓ hcomp he hq' hreg hR hx ho hK hb l
  unfold pairing at hf
  rw [hk,hD] at hf
  refine hf.trans ?_
  have he := hprice (u := 1) hpos hle hsmall
  rwa [Real.one_rpow,mul_one] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
