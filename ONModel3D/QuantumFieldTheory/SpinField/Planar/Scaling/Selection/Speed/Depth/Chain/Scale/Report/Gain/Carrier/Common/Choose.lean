module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Choose the physical and signed estimates at once, with room for
both the spin wall and the strict domain of the stationary reader. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common

open Meet Meet.Restart Meet.Restart.Tagged Meet.Restart.Tagged.Omit
open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter.Restart.Symmetry (Group3 Arranged Adapted Invariant site site_add site_box bits)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}
    {ε d : ℝ} {c : Spacing} {q r n : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ψ : RealTest}

open Equator.Window.Prediction (gap)
open Letter.Packet.Field (Margin)

structure Prepared (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ξ θ τ δ t : ℝ) (g : ↥(box n) → RealTest) (m : ℕ) : Prop where
  wide : 2 ≤ m
  joint : Chain.Gain.Joint hν hS h hψ ξ θ (min τ (δ/2)) g m ((width m:ℝ)^Δ) t (1/2)
  gap : ∀ a i, Recovery.Letter.Restart.Mask.coefficient m (Tag.menu ψ f) g a i ≠ 0 →
    gap 0 i + 2 ≤ m
  fit : ∃ a, 0 < a ∧ a < 1/2 ∧ Margin (Omit.channel ψ f R e ξ g m ((width m:ℝ)^Δ) t) a
  ready : ∀ k : ℕ, ∀ᶠ L in Meet.Restart.joint hν S p Q c,
    Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)
  contraction : Recovery.Letter.Restart.Mask.Contract hν S (Q.map fun ω => c.val • ω)
    Δ ψ f R e ξ δ t g m

theorem choose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (h : Tag.Fits ν ε f R e d)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ θ > (0:ℝ), ∀ τ > (0:ℝ),
    ∃ δ > (0:ℝ), ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
      ∀ᶠ m in atTop, Prepared hν hS p μ Δ c h hψ.interior ξ θ τ δ t g m := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha₀,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Recovery.Letter.Restart.Mask.contract hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) hΔ₁
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha₀ href f h.channel_stable h.analytic
  obtain ⟨v,hv,hv'⟩ := Chain.Gain.rules hν hS h hψ.interior hψ.positive hψ.nonneg hψ.margin hΔ₁
  refine ⟨min u v,lt_min hu hv,fun ξ hξ => ?_⟩
  obtain ⟨θ,hθ,hjoint⟩ := hv' ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩
  refine ⟨θ,hθ,fun τ hτ => ?_⟩
  obtain ⟨δ,T,hδ,hT,hstep⟩ := hn ξ hξ.1 (hξ.2.trans (min_le_left _ _))
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ := hjoint (min τ (δ/2)) T (1/2) (lt_min hτ (half_pos hδ)) hT
    (by norm_num)
  obtain ⟨n,g,hrg,hg',ha'⟩ := Omit.prepared hν hS hp hμ hΔ hc hψ hi ht ht₁
  obtain ⟨N,hN,hwall⟩ := Chain.Gain.margin h hψ.margin
  obtain ⟨b,hb,hb',hfit⟩ := Letter.Packet.Field.margin h hψ hg'
  refine ⟨δ,hδ,t,⟨ht,ht₁⟩,n,g,hrg,?_⟩
  filter_upwards [hstep t ht ht₂ g,hpass g hg',hwall g hg',hfit,eventually_ge_atTop (200*N)]
    with m hs hj hw hf hm
  refine ⟨by omega,hj,fun a i hne => ?_,⟨b,hb,hb',hf ξ _ t⟩,ha' m,hs⟩
  have hn : 200 ≤ width m/N := (Nat.le_div_iff_mul_le (by omega)).mpr (hm.trans (by unfold width; omega))
  have := hw a i hne
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common
