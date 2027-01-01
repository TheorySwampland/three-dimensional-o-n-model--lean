module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Trial
import Mathlib.Tactic.Linarith

/-! Choose the entry radius uniformly for signed arcs using their common calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal


open Stress NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine)
open UniqueCFT.Report (Law)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {c : Spacing}
    {A J : Type} [Fintype A] [MeasurableSpace A] [Fintype J] {q r m L : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {g : J → RealTest} {e : Tag.Gain} {ε d Δ t D V τ z ξ b₀ b₁ : ℝ}


open Uniqueness.Rank.Radial.Wall.Read (gain)
open Selection.Letter.Packet.Field (rebase)
open Recovery.Letter.Restart.Symmetry (bits Group3)
open Spherical.Cell (SignedChoice)

set_option maxHeartbeats 1000000 in
theorem signed_prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (e : Tag.Gain)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) (hg : 0 < gain μ)
    (hC : SignedChoice μ Δ (probe μ c ψ) e) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
    ∃ a > (0:ℝ), ∃ T > (0:ℝ), ∀ t > (0:ℝ), t ≤ T →
    ∀ {J : Type} [Fintype J] (g : J → RealTest),
      let F := Normalize.table J t (Tag.channel e R ξ)
      ∀ L ≥ (0:ℝ), (∀ b, Noise.Control (fun x => (F x).mass b) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass b) x‖ ≤ L) →
      ∃ H > (0:ℝ), ∃ χ > (0:ℝ), ∀ D, Lookup.Approximation F L H χ D →
        ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
          (∀ᶠ l in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z (t/2) l) →
          ∀ ρ : Group3 →* Equiv.Perm A, ∀ τ < a,
            SignedValid μ Δ c ψ (bits ρ) (reader h ψ ξ) (Lookup.channel ψ f g m z D) τ := by
  obtain ⟨x,hx,h₁⟩ := hC
  obtain ⟨y,hy,h₂⟩ := physical hν hS hp hμ hΔ hc e hψ
  obtain ⟨hl,hu⟩ := Meet.Restart.Tagged.dimension hν hS hp hμ hΔ
  refine ⟨min x y,lt_min hx hy,?_⟩
  intro ξ hξ A _ _ q r f R ε d h
  obtain ⟨ζ,hζ,hζ',a,ha,M,hM,hm⟩ := h₁ ξ ⟨hξ.1,hξ.2.trans (min_le_left _ _)⟩
  obtain ⟨b₀,hb₀,b₁,hs⟩ := h₂ ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩
  obtain ⟨C,hC',hcal⟩ := hs h
  obtain ⟨K,hK⟩ := h.channel_stable ξ
  obtain ⟨T,hT,hstep⟩ := Response.Rule.trial hu hζ (by linarith only [hl,hζ]) hζ'
    ψ f hK (by norm_num : (0:ℝ) < 1/2) 2 hM hb₀ b₁ C
  refine ⟨a,ha,T,hT,?_⟩
  intro t ht ht' J _ g F L hL hF
  obtain ⟨V,hV,hv⟩ := hcal t ht g
  obtain ⟨H,hH,χ,hχ,κ,hκ,hr⟩ := hstep t ht ht' g L hL hF V hV.le
  refine ⟨H,hH,χ,hχ,fun D hD => ?_⟩
  filter_upwards [hv κ hκ,hr hD] with m hV' htr
  intro z hready ρ τ hτ
  have hobs := rebase_precise hg (hV' hready)
  let U := rebase μ c (reader h ψ ξ)
  refine ⟨a,hτ,?_⟩
  intro I l _ _ P δ hArc hP
  have hpr := hm ρ U (marker h) l P δ hArc
  obtain ⟨_,_,k,G,_,_,_,hgo⟩ := hArc
  filter_upwards [hpr,hP.eventually hobs,hgo] with i hi hh hi'
  exact htr hi'.2.1.covariance hi.1 hi.2 hh

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
