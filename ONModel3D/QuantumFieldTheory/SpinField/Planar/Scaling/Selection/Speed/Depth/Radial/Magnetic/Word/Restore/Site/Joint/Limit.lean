module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Joint.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Limit

/-! The bounded point approximants converge jointly to the weighted kernel
on every separated finite stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word mix)
open Meet.Calibration (normalized enlarge)
open Product (Markov Placement physical)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {W : Reader (A × Tag.Bits)}
    {m g n : ℕ} {a : Fin n → Signal.Mark} {z : Fin n → Point 2} {D u : Fin n → ℝ}
    {ψ : RealTest} {Q : FieldLaw 2}


variable (s : Spherical.Data μ K δ) (hg : Reference.Generates G μ)

include s hg in
theorem joint_limit (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hp : ∀ r : Spacing, r.val ≤ 1 → Placement m g a z r)
    (hD : ∀ i, 0 < D i ∧ D i ≤ C * scale m g (a i))
    (hh : ∀ i, (Real.sqrt (u i))⁻¹ ≤ C*(D i)^δ)
    (hC : 1 ≤ C) (hc : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hm : Markov μ)
    (hb : Product.Priced μ W δ ℓ m g C B)
    (hs : Spherical.Smooth K) (hi : Function.Injective z) :
    Tendsto (fun k => ∫ ω, word univ (physical μ W δ ℓ m g a z D (zoom k)) ω ∂μ.toMeasure)
      atTop (𝓝 (weightedKernel K δ (fun i => (a i).2.2) D z)) := by
  refine (joint_step s hg hu hd hd' hψ hp hD hh hC hc hL hσ hσ' hm hb).converges ?_
  exact fun _ he => smooth_limit s hs hψ _ hi (fun i => (hD i).1) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
