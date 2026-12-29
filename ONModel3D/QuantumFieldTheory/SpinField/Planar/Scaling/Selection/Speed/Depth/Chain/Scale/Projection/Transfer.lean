module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Tangent

/-! The original sensor supplies the admissibility estimate at
the initial scale. Its signed action agrees with that of the
reduced sensor throughout the trajectory, including step zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Thermal.Exclusion.Wall.Prediction (Pin)
open Gain (stages)
open Gain.Private (wall)
open Stress.Fixed (Observable)
local notation "Ω" => SpinConfiguration 2

variable {p : RealTest} {c : Spacing} {k : ℕ}

theorem advance_eq (hS : IsRawField S) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (h₀ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (p : RealTest) (c : Spacing) (freq : ℝ) (hl : 1 ≤ L)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) (n : ℕ) (W : Ω → A × Tag.Bits → ℝ) :
    let Q := sensor (Tagged.tight h freq hψ) hS (Seed.scale ν S p c) L
    let P := source ν hS p c h₀ (R 0) e freq hl
    let K := Mask.update ψ f R e freq g m z t
    Gain.advance m K (stages Q m K n) W = Gain.advance m K (stages P m K n) W := by
  intro Q P K
  refine congrArg (Gain.Private.wall (combine m (radius m L n))) ?_
  funext σ a
  refine (Flow.integer_direction hS h hψ p c freq L g m z t n W σ a).trans ?_
  unfold Gain.Private.output Noise.laws
  rw [stages_read]
  rfl

theorem transfer (u : Gain.Joint hν hS h hψ freq δ τ g m z t (1/4))
    {H r₀ b : ℝ} (hH : 0 < H) (haw : Pin H) (hr : 0 ≤ r₀)
    (hδ : Real.sqrt H*r₀ ≤ δ/2) (hτ : τ ≤ δ/2)
    (h₀ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hl : 1 ≤ L)
    (hy : ∀ i ≤ k, 4*(width m:ℝ)^i ≤ (width L:ℝ))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (hi : let U := Tagged.tight h freq hψ
      square (sensor U hS (boxUnit hν) L) (sensor U hS (Seed.scale ν S p c) L) ≤ r₀^2)
    (hs : ∀ i < k, accepted ν g m z t L i)
    (B : ℕ → Observable) (hb : ∀ i ≤ k, Scalar (radius m L i) (B i))
    (hb₀ : 0 ≤ b) :
    let K := Mask.update ψ f R e freq g m z t
    let P := source ν hS p c h₀ (R 0) e freq hl
    let V := start ν S p c ψ (R 0) e freq L
    Gain.size L (current P K V B 0) ≤ b*2^k →
    (∀ i < k, Gain.size (radius m L (i+1)) (wall (radius m L (i+1))
      (forcing P K V B i)) ≤ b*2^(k-(i+1))) →
    Gain.size (radius m L k) (current P K V B k) ≤ 2*b := by
  intro K P V hstart hstep
  let r := Seed.scale ν S p c
  let Q := sensor (Tagged.tight h freq hψ) hS r L
  have hq : square (Tag.ideal ν ψ f R h.continuous e freq L) Q ≤ r₀^2 := by
    rw [← Tagged.original hν hS h hψ freq]
    exact hi
  have hadj (i) (hi : i ≤ k) : Gain.Tangent (radius m L i) (adjusted P K V B i) :=
    adjusted_tangent hS h₀ hl (hy i hi) ht c (R 0) f R e freq g z t B (hb i hi)
  refine u.iterate hH haw hr hδ hτ (Seed.calibrated hν hS h hψ freq r L).aligned
    (Seed.repeated hν hS h hψ freq r L) (Seed.read_continuous hν hS h hψ freq r L) hq hs
    (current P K V B) (fun i hi => tangent_wall (radius_pos hl m i) (hadj i hi)) hb₀ hstart ?_
  intro _ i hi
  have hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a :=
    Flow.entrance_continuous hS _
  rw [advance_eq hS h hψ h₀ p c freq hl g m z t i,
    current_step P K V B hl hp i (hadj i hi.le).continuous (hadj (i+1) hi).continuous]
  exact hstep i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
