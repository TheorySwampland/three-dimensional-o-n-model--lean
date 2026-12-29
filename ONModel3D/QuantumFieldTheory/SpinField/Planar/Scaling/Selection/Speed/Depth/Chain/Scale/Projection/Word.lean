module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Curve

/-! The three local costs controlling the actual derivative of
a finite box word at an odd lattice width. -/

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

theorem word (u : Gain.Joint hν hS h hψ freq δ τ g m z t (1/4))
    {H r₀ b : ℝ} (hH : 0 < H) (haw : Pin H) (hr : 0 ≤ r₀)
    (hδ : Real.sqrt H*r₀ ≤ δ/2) (hτ : τ ≤ δ/2)
    (h₀ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hl : 1 ≤ L)
    (hy : ∀ i ≤ k, 4*(width m:ℝ)^i ≤ (width L:ℝ))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (hi : let U := Tagged.tight h freq hψ
      square (sensor U hS (boxUnit hν) L) (sensor U hS (Seed.scale ν S p c) L) ≤ r₀^2)
    (hs : ∀ i < k, accepted ν g m z t L i)
    (B : ℕ → Observable) (hb : ∀ i ≤ k, Scalar (radius m L i) (B i))
    (hb₀ : 0 ≤ b) {N : ℕ} (v : Word (A × Tag.Bits) N) :
    let K := Mask.update ψ f R e freq g m z t
    let P := source ν hS p c h₀ (R 0) e freq hl
    let V := start ν S p c ψ (R 0) e freq L
    Gain.size L (current P K V B 0) ≤ b*2^k →
    (∀ i < k, Gain.size (radius m L (i+1)) (wall (radius m L (i+1))
      (forcing P K V B i)) ≤ b*2^(k-(i+1))) →
    |outside ν (stages P m K k) (velocity P K V k) (adjusted P K V B k) v| ≤ b →
    |Flow.wordDerivative ν S p c ψ (R 0) e freq K k (Real.log (width L)) v| ≤
      (box N).card * H * (2*b) + b := by
  intro K P V hstart hstep hout
  have hcurrent := transfer u hH haw hr hδ hτ h₀ hl hy ht hi hs B hb hb₀ hstart hstep
  have hadj : Gain.Tangent (radius m L k) (adjusted P K V B k) :=
    adjusted_tangent hS h₀ hl (hy k le_rfl) ht c (R 0) f R e freq g z t B (hb k le_rfl)
  have hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a :=
    Flow.entrance_continuous hS _
  have hv : ∀ i a, Continuous fun σ => V σ i a := start_continuous hS ht
  have he := terminal hν hH haw (radius_pos hl m k) (Gain.stages_continuous P m K hp k)
    (velocity_continuous P K V hp hv k) hadj.continuous hadj.support v
  have hd : Flow.wordDerivative ν S p c ψ (R 0) e freq K k (Real.log (width L)) v =
      ∫ σ, Flow.slope ((stages P m K k).read σ) (velocity P K V k σ) v ∂ν.toMeasure := by
    simp only [stages_read]
    rfl
  rw [hd]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hcurrent (by positivity)) hout)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
