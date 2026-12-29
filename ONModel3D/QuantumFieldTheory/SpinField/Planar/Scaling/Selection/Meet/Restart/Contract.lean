module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Noiseless
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Summable adjacent differences for the actual calibrated update
of a single conformal magnetic cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ : ℝ} (h : Tag.Fits ν ε f R e d)

theorem deterministic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (t : ℝ)
    (hready : ∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L))
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ
      (row h ψ freq g m ((width m:ℝ)^Δ) t L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    (he : Recovery.Letter.Restart.Noiseless hν S (μ.map fun ω => c.val • ω)
      Δ ψ f R e freq δ t g m) :
    let z := (width m:ℝ)^Δ
    ∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ L in joint hν S p μ c,
      idealLoss h ψ freq g m z t n L ≤ gap h ψ freq g m z t n L/16 + η := by
  intro z n
  obtain ⟨X,Y,hX,hY⟩ := Depth.visits h ψ freq g m z t hν hS hp hμ hΔ hc hψ n
  obtain ⟨hn,hn'⟩ := Depth.near h ψ freq g m z t hν hS hp hμ hΔ hc ha n
  refine he (Depth.tendsto hν hS hp hμ hΔ hc m n) (Depth.dilation hν hS hp hμ hΔ hc m n)
    (Depth.field hν hS hp hμ hΔ hc m n) hX (longer_aligned h ψ freq g m z t n)
    hY (shorter_aligned h ψ freq g m z t n) hn hn' ?_
  filter_upwards [hready (n+2)] with L hL
  exact (congrFun (Depth.width_eq m n) L).symm ▸ hL

/-- Every sufficiently wide odd update has the same tolerances
at each fixed restart depth. No rate of convergence of the magnetic
law, and no gap hypothesis, is required. -/
theorem contracted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
      (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
        Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Match ν d (row h ψ freq g m z t L k)
            (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
        Adjacent h (joint hν S p μ c) ψ freq g m z t := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Recovery.Letter.Restart.noiseless hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) (by linarith only [hΔ₁])
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha href f h.channel_stable
  obtain ⟨v,hv,hm⟩ := h.precise hr hg Current.bounded_twist hψ.positive hψ.nonneg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)
  refine ⟨min u v,lt_min hu hv,fun freq hf hf' => ?_⟩
  obtain ⟨δ,T,hδ,hT,hstep⟩ := hn freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ := hm freq hf (hf'.trans (min_le_right _ _)) δ T hδ hT
  obtain ⟨n,g,hg',ha'⟩ := prepare hν hS hp hμ hΔ hc hψ ht ht₁
  refine ⟨t,ht,ht₁,n,g,hg',ha',?_⟩
  filter_upwards [hstep t ht ht₂ g,hpass g,adjacent h (joint hν S p μ c) ψ freq g hν hΔ₁ ht]
    with m h₁ h₂ h₃
  intro z
  have hi := h₂ z (ha' m)
  exact ⟨fun k => (hi k).mono fun _ hx => hx.mono (min_le_left _ _),
    h₃ (deterministic h hν hS hp hμ hΔ hc hψ.interior freq g m t (ha' m)
      (fun k => (hi k).mono fun _ hx => hx.mono (min_le_right _ _)) h₁)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
end
