module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Contraction for paired masked updates at every fixed depth.
The two widths have identical terminal support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "MaskUpdate" => Recovery.Letter.Restart.Mask.update

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ : ℝ} (h : Tag.Fits ν ε f R e d)

private theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ (row h ψ freq g m z t L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) (n : ℕ) :
    let D := fun L => combine (extent m n) (combine m L)
    let F := joint hν S p μ c
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (longer h ψ freq g m z t n L)) ∧
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (shorter h ψ freq g m z t n L)) := by
  have ht : Tendsto (combine m) (joint hν S p μ c) (joint hν S p μ c) :=
    revisit hν hS hp hμ hΔ hc m 1
  have hv := (ha (n+1)).and (ht.eventually (ha n))
  refine Filter.eventually_and.mp ?_
  filter_upwards [hv] with L hL
  let U := Tag.ideal ν ψ f R h.continuous e freq
  have he := comparison U (longer h ψ freq g m z t n L)
    (row h ψ freq g m z t L (n+1)) (same_width L n)
    (longer_read h ψ freq g m z t n L) hL.1
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (combine (extent m n) (combine m L))
  exact ⟨hi.bound (he.global 0) 0,hi.bound (hL.2.global 0) 0⟩

theorem adjacent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (t : ℝ)
    (hready : ∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L))
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ
      (row h ψ freq g m ((width m:ℝ)^Δ) t L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    (he : Recovery.Letter.Restart.Mask.Contract hν S (μ.map fun ω => c.val • ω)
      Δ ψ f R e freq δ t g m) :
    Adjacent h ψ freq g m ((width m:ℝ)^Δ) t (joint hν S p μ c) := by
  let z := (width m:ℝ)^Δ
  refine of_step h ψ freq g m z t hν fun n η hη => ?_
  have ht : Tendsto id (joint hν S p μ c) atTop :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hrow := Recovery.Letter.Restart.adjacent h freq (MaskUpdate ψ f R e freq g m z t)
    hν hS hp hμ (scales hΔ) ht (along.mono_left inf_le_left) hψ n
  choose X Y hX hY using hrow
  obtain ⟨hn,hn'⟩ := near h hν hS hp hμ hΔ hc freq g m z t ha n
  have hs : ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m z t (combine (extent m n) (combine m L)) := by
    filter_upwards [hready (n+2)] with L hL
    exact (congrFun (Depth.width_eq m n) L).symm ▸ hL
  have hb := he (P := longer h ψ freq g m z t n) (Q := shorter h ψ freq g m z t n)
    (Depth.tendsto hν hS hp hμ hΔ hc m n) (Depth.dilation hν hS hp hμ hΔ hc m n)
    (Depth.field hν hS hp hμ hΔ hc m n) hX (fun L => (aligned h ψ freq g m z t n L).1)
    hY (fun L => (aligned h ψ freq g m z t n L).2) hn hn' hs
    (fun L => gap_all h ψ freq g m z t n L hν) η hη
  filter_upwards [hb] with L hL
  rw [next]
  exact hL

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
        Adjacent h ψ freq g m z t (joint hν S p μ c) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Recovery.Letter.Restart.Mask.contract hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) hΔ₁
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha href f h.channel_stable h.analytic
  obtain ⟨v,hv,hm⟩ := Recovery.Letter.Restart.Mask.precise h hr hg Current.bounded_twist
    hψ.positive hψ.nonneg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2) hΔ₁
  refine ⟨min u v,lt_min hu hv,fun freq hf hf' => ?_⟩
  obtain ⟨δ,T,hδ,hT,hstep⟩ := hn freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ := hm freq hf (hf'.trans (min_le_right _ _)) δ T hδ hT
  obtain ⟨n,g,hg',ha'⟩ := prepare hν hS hp hμ hΔ hc hψ ht ht₁
  refine ⟨t,ht,ht₁,n,g,hg',ha',?_⟩
  filter_upwards [hstep t ht ht₂ g,hpass g] with m h₁ h₂
  intro z
  have hi := h₂ (ha' m)
  exact ⟨fun k => (hi k).mono fun _ hx => hx.mono (min_le_left _ _),
    adjacent h hν hS hp hμ hΔ hc hψ.interior freq g m t (ha' m)
      (fun k => (hi k).mono fun _ hx => hx.mono (min_le_right _ _)) h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
