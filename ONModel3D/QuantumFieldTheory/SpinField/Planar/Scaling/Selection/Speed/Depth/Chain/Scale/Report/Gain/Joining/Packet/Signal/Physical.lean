module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Ideal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Fourth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the signal bounds before the table regularization. The fourth moment may depend on the auxiliary grid but is fixed before the width. -/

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

open Meet.Restart

def Supports (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (μ : FieldLaw 2) (c : Spacing) (ψ : RealTest) (Δ : ℝ)
    (h : Tag.Fits ν ε f R e d) (ξ b₀ b₁ D : ℝ) : Prop :=
  ∀ t > (0:ℝ), ∀ {J : Type} [Fintype J] (g : J → RealTest),
    ∃ V > (0:ℝ), ∀ τ > (0:ℝ), ∀ᶠ m : ℕ in atTop,
      let z := (width m:ℝ)^Δ
      (∀ᶠ L in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z (t/2) L) →
      ∀ᶠ P : FieldLaw 2 in 𝓝 (μ.map fun ω => c.val • ω),
        Response.Block.Precise P ψ f g m z t D (reader h ψ ξ) b₀ b₁ V τ

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (e : Tag.Gain)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ b₀ > (0:ℝ), ∃ b₁ : ℝ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
    ∃ D > (0:ℝ), Supports hν S p μ c ψ Δ h ξ b₀ b₁ D := by
  obtain ⟨K,B,D₀,α,C,hr,hg⟩ := Tagged.rate hν
  have hd := (Tagged.dimension hν hS hp hμ hΔ).2
  obtain ⟨ξ₀,hξ₀,hk⟩ := Stair.single hr hg Current.bounded_twist hψ.positive hψ.nonneg e
  refine ⟨ξ₀,hξ₀,fun ξ hξ => ?_⟩
  obtain ⟨δ,b₀,b₁,hδ,hb₀,_,hs⟩ := hk ξ hξ.1 hξ.2
  refine ⟨b₀,hb₀,b₁,?_⟩
  intro A _ _ q r f R ε d h
  obtain ⟨D,hD,hpower⟩ := Stair.main_bound hν (Tag.menu ψ f)
  refine ⟨64*(D+1),by positivity,?_⟩
  intro t ht J _ g
  obtain ⟨V,hV,hfour⟩ := Normalize.Coin.Pair.fourth hν (Tag.menu ψ f) g Prod.snd
  refine ⟨64*(V+1),by positivity,fun τ hτ => ?_⟩
  have hu := Mask.erase (ν := ν) ψ f g hb₀ (hd.trans (by norm_num : (3:ℝ)/4 < 3))
    (by positivity : 0 < τ/256)
  filter_upwards [hu,hs f g (τ/256/4) (by positivity)] with m hm hm'
  intro z ha
  refine transfer (by positivity) ht (by positivity) hτ hb₀ (Tagged.regular h ψ ξ)
    (Sphere.Wall.continuous_sample ν hS)
    (Selection.Letter.Packet.Field.field_limit hν hS hp hμ hΔ hc m 0) ?_
  filter_upwards [ha] with L hL
  let P := Tag.ideal ν ψ f R h.continuous e ξ L
  let Z := Stair.total ν 0 (combine m L) (Tag.menu ψ f) g Prod.snd 0
  have hP := Tag.ideal_calibrated ν ψ f R h.continuous e ξ L
  obtain ⟨b,hb,hb'⟩ := hm' P hL.radius hP.aligned (hP.initial ν hδ.le 0) hL.ratio
  have hz : Continuous Z := Stair.continuous_readings ..
  refine ⟨b,hb,Z,hz,?_,?_,?_,?_⟩
  · refine (hpower (FreeExterior.full hν _) g Prod.snd).trans ?_
    linarith
  · exact hL.accuracy (π := ν) (i := 0) (FreeExterior.full hν _)
  · refine (hfour (FreeExterior.full hν _)).trans ?_
    linarith
  rw [ideal hν hS h hψ.interior]
  exact hm hP.aligned hb.1 hz hb'

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
