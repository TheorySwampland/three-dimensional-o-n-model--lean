module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.North

/-! A simultaneous displacement of the entire configuration avoids the intermediate pole. Limits need only the stated endpoint chart domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open Spherical
open Spherical.Atlas (change north north_norm openDomain factorAt)
open Spherical.Mixed (scale compose scale_compose)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open Planar.Recovery.Letter.Restart.Symmetry (Signed point)
open QFTInfra.Foundation (Point)
open UniqueCFT (specialMap specialDenom sqLength)
open UniqueCFT.Kelvin (inv inv_inv)
open Finset Filter
open scoped Topology

variable {q : ℕ} {J : Type} [CommRing J] {K : Cloud q → J} {C : Fin q → ℝ → J}
    {x : Cloud q} {z z' : Atlas.Space}

variable [TopologicalSpace J] [ContinuousMul J] [T2Space J]

theorem Rule.change (h : Rule K C)
    (hc : ∀ i x, 0 < x → ContinuousAt (C i) x)
    (hk : ∀ x, Function.Injective x → ContinuousAt K x)
    (hz : ‖z‖ = 1) (hw : ‖z'‖ = 1) (hx : Function.Injective x)
    (ha : ∀ i, x i ∈ openDomain z z') :
    (∏ i, C i (scale z z' (x i)).val) * K (Atlas.change z z' ∘ x) = K x := by
  let a := 𝓝[≠] (0 : Point 2)
  let y := fun (v : Point 2) i => x i + v
  have hy (v) : Function.Injective (y v) := fun _ _ he => hx (add_right_cancel he)
  have hd : ∀ᶠ v in a, ∀ i, y v i ∈ openDomain z z' :=
    eventually_all.mpr fun i => (Mixed.Magnetic.translated (x i)).eventually
      ((Atlas.domain_open z z').eventually_mem (ha i))
  have ht : ∀ᶠ v in a, ∀ i, y v i ∈ openDomain z north :=
    eventually_all.mpr fun i => Mixed.Magnetic.avoids (x i) z
  have hf (i) : Tendsto (fun v => Atlas.change z z' (y v i)) a (𝓝 (Atlas.change z z' (x i))) :=
    (Atlas.change_smooth hz hw (ha i)).continuousAt.tendsto.comp (Mixed.Magnetic.translated _)
  have hu : Tendsto (fun v => Atlas.change z z' ∘ y v) a (𝓝 (Atlas.change z z' ∘ x)) :=
    tendsto_pi_nhds.mpr hf
  have hp : Tendsto (fun v => ∏ i, C i (scale z z' (y v i)).val) a
      (𝓝 (∏ i, C i (scale z z' (x i)).val)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hr : Tendsto (fun v => (scale z z' (y v i)).val) a (𝓝 (scale z z' (x i)).val) :=
      ((Atlas.unit_smooth.continuous.tendsto _).comp (Mixed.Magnetic.translated (x i))).div
        ((Atlas.unit_smooth.continuous.tendsto _).comp (hf i)) (Atlas.unit_pos _).ne'
    exact (hc i _ (scale _ _ _).property).tendsto.comp hr
  have hs := hp.mul ((hk _ (Mixed.Magnetic.injective hz hw hx ha)).tendsto.comp hu)
  refine tendsto_nhds_unique_of_eventuallyEq hs tendsto_const_nhds ?_
  filter_upwards [hd,ht] with v hv hv'
  exact (h.across hz hw (hy v) hv hv').trans (h.shift hx v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
